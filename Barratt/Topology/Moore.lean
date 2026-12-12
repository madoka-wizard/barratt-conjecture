import Barratt.Space

/-!
Cubical Moore extensions. The domain models a sphere with a cone attached
along the iterated doubling map in one coordinate. A map out of this space
with prescribed bottom representative exists iff its class is killed by 2^k.
This argument uses Mathlib's homotopy relation, not an exactness assumption.
-/

noncomputable section
namespace Barratt.CubeMap

open scoped unitInterval Topology

variable {N : Type} [DecidableEq N] [Nonempty N] {D E : Based}
abbrev Rep (N : Type) (D : Based) := ↥(GenLoop N D.carrier D.pt)

def cl (g : Rep N D) : HomotopyGroup N D.carrier D.pt := ⟦g⟧

def repeatDouble (i : N) : Nat → Rep N D → Rep N D
  | 0, g => g
  | k+1, g => let p := repeatDouble i k g; GenLoop.transAt i p p

theorem cl_repeat (i : N) (k : Nat) (g : Rep N D) :
    cl (repeatDouble i k g) = cl g ^ (2 ^ k) := by
  induction k with
  | zero => simp [repeatDouble]
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_two, ← ih]
    exact (HomotopyGroup.mul_spec (i := i) (p := repeatDouble i k g)
      (q := repeatDouble i k g)).symm

def post (u : D.Map E) : C(Rep N D, Rep N E) where
  toFun p := ⟨u.f.comp p.val, fun y hy => (congrArg u.f (p.property y hy)).trans u.base⟩
  continuous_toFun := ((ContinuousMap.continuous_postcomp u.f).comp
    continuous_subtype_val).subtype_mk _

omit [DecidableEq N] [Nonempty N] in
theorem post_const (u : D.Map E) :
    post (N := N) u GenLoop.const = GenLoop.const :=
  GenLoop.ext _ _ fun _ => u.base

omit [Nonempty N] in
theorem post_repeat (i : N) (k : Nat) (g : Rep N D) (u : D.Map E) :
    post u (repeatDouble i k g) = repeatDouble i k (post u g) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [repeatDouble, ← ih]
    apply GenLoop.ext
    intro t
    simp only [post, GenLoop.transAt, GenLoop.coe_copy, ContinuousMap.coe_mk,
      GenLoop.mk_apply, ContinuousMap.comp_apply, GenLoop.coe_coe]
    split <;> rfl

theorem null_iff (g : Rep N D) : cl g = 1 ↔ Nonempty (Path g GenLoop.const) := by
  change (⟦g⟧ : Quotient (GenLoop.Homotopic.setoid N D.pt)) = ⟦GenLoop.const⟧ ↔ _
  rw [Quotient.eq]
  change GenLoop.Homotopic g GenLoop.const ↔ _
  constructor
  · rintro ⟨H⟩
    refine ⟨{ toFun := fun t => ⟨H.toContinuousMap.curry t, fun y hy =>
                (H.eq_fst t hy).trans (g.property y hy)⟩
              continuous_toFun := H.toContinuousMap.curry.continuous.subtype_mk _
              source' := GenLoop.ext _ _ (fun y => H.apply_zero y)
              target' := GenLoop.ext _ _ (fun y => H.apply_one y) }⟩
  · rintro ⟨p⟩
    refine ⟨{ toFun := fun ty => p ty.1 ty.2
              continuous_toFun := by fun_prop
              map_zero_left := fun y => by simp
              map_one_left := fun y => by simp
              prop' := fun t y hy => ((p t).property y hy).trans (g.property y hy).symm }⟩

/-- Reduced sphere I^N / ∂I^N. -/
def sphere (N : Type) : Based :=
  Based.collapse ⟨(N → I), fun _ => 0⟩ (· ∈ Cube.boundary N)

def universal : Rep N (sphere N) :=
  ⟨⟨Quot.mk _, continuous_quot_mk⟩, fun _ hy =>
    Quot.sound ⟨hy, ⟨Classical.arbitrary N, Or.inl rfl⟩⟩⟩

def descend (g : Rep N D) : (sphere N).Map D where
  f := ⟨Quot.lift g (fun a b h => (g.property a h.1).trans (g.property b h.2).symm),
    continuous_quot_lift _ g.val.continuous⟩
  base := g.property _ ⟨Classical.arbitrary N, Or.inl rfl⟩

omit [DecidableEq N] in
@[simp] theorem post_universal (g : Rep N D) : post (descend g) universal = g := rfl

/-- The reduced mapping cone, presented by its bottom sphere and the cone
on a cube with its side boundary collapsed. -/
inductive Rel (i : N) (k : Nat) :
    ((sphere N).carrier ⊕ I × (N → I)) → ((sphere N).carrier ⊕ I × (N → I)) → Prop
  | attach (y : N → I) : Rel i k (.inr (0,y)) (.inl (repeatDouble i k universal y))
  | tip (y : N → I) : Rel i k (.inr (1,y)) (.inl (sphere N).pt)
  | side (s : I) (y : N → I) (hy : y ∈ Cube.boundary N) :
      Rel i k (.inr (s,y)) (.inl (sphere N).pt)

def moore (i : N) (k : Nat) : Based :=
  ⟨Quot (Rel i k), Quot.mk _ (.inl (sphere N).pt)⟩

def lower (i : N) (k : Nat) : (sphere N).Map (moore i k) :=
  ⟨⟨fun z => Quot.mk _ (.inl z), continuous_quot_mk.comp continuous_inl⟩, rfl⟩

structure Extension (i : N) (k : Nat) (g : Rep N D) where
  map : (moore i k).Map D
  onBottom : ∀ z, map.f ((lower i k).f z) = (descend g).f z

theorem extension_iff (i : N) (k : Nat) (g : Rep N D) :
    Nonempty (Extension i k g) ↔ cl g ^ (2 ^ k) = 1 := by
  rw [← cl_repeat, ← post_universal g, ← post_repeat]
  generalize descend g = u
  constructor
  · rintro ⟨e⟩
    have hu : ∀ z, (descend (post u universal)).f z = u.f z := by
      intro z
      exact Quot.inductionOn z fun _ => rfl
    apply Quotient.sound
    change GenLoop.Homotopic (post u (repeatDouble i k universal)) GenLoop.const
    refine ⟨{ toFun := fun ty => e.map.f (Quot.mk (Rel i k) (.inr ty))
              continuous_toFun := e.map.f.continuous.comp (continuous_quot_mk.comp continuous_inr)
              map_zero_left := fun y => ?_
              map_one_left := fun y => ?_
              prop' := fun t y hy => ?_ }⟩
    · exact (congrArg e.map.f (Quot.sound (.attach y))).trans ((e.onBottom _).trans (hu _))
    · exact (congrArg e.map.f (Quot.sound (.tip y))).trans e.map.base
    · exact ((congrArg e.map.f (Quot.sound (.side t y hy))).trans e.map.base).trans
        ((post u (repeatDouble i k universal)).property y hy).symm
  · intro h
    obtain ⟨p⟩ := (null_iff _).mp h
    let F := Sum.elim u.f (fun ty : I × (N → I) => p ty.1 ty.2)
    have hc : Continuous F := u.f.continuous.sumElim (by fun_prop)
    have hr : ∀ a b, Rel i k a b → F a = F b := by
      intro a b r
      cases r with
      | attach y =>
        change p 0 y = _
        rw [p.source]
        rfl
      | tip y =>
        change p 1 y = u.f (sphere N).pt
        rw [p.target, u.base]
        rfl
      | side s y hy => exact ((p s).property y hy).trans u.base.symm
    refine ⟨⟨⟨⟨Quot.lift F hr, continuous_quot_lift hr hc⟩, u.base⟩, ?_⟩⟩
    intro z
    exact Quot.inductionOn z fun _ => rfl

end Barratt.CubeMap
