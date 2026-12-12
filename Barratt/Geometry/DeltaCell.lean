import Barratt.Topology.Pinch
import Barratt.Topology.Smash
import Barratt.Projective.HopfCone
import Barratt.Geometry.Swap
import Barratt.Topology.Frames

/-! The two pinches on the extended James word. -/
noncomputable section
namespace Barratt

namespace Based

variable {A B C : Based}

def thenMap (u : A.Map B) (v : B.Map C) : A.Map C where
  f := v.f.comp u.f
  base := (congrArg v.f u.base).trans v.base

/-- Apply u to the second letter in a smash product. -/
def smashLeft (D : Based) (u : A.Map B) :
    Map (D.smash A) (D.smash B) where
  f := ⟨Quot.map (fun p : D.carrier × A.carrier => (p.1, u.f p.2)) (by
          intro a b h
          have aux (z : D.carrier × A.carrier) (hz : z.1 = D.pt ∨ z.2 = A.pt) :
              z.1 = D.pt ∨ u.f z.2 = B.pt :=
            hz.imp id (fun e => (congrArg u.f e).trans u.base)
          exact ⟨aux a h.1, aux b h.2⟩), continuous_quot_map _ (by fun_prop)⟩
  base := by
    change Quot.mk _ (D.pt, u.f A.pt) = Quot.mk _ (D.pt, B.pt)
    rw [u.base]

end Based

/-- A model of ΣA appearing as the *quotient* of Y, with the innermost
suspension written inside the first factor of the smash product. -/
def TopA := (S1.sus.smash HP2).susp 18

def q : Based.Map Y TopA := Based.suspMap (Based.smashRight pinchMoore HP2) 18
theorem pinch_is_suspension : pinch = Based.susMap q := rfl

def W := Y.smash TopA

def rightPinch : (Y.smash Y).Map W := Based.smashLeft Y q
def leftPinch : W.Map (TopA.smash TopA) := Based.smashRight q TopA

end Barratt

end

/-! Glue one arm, a rotating middle path, and the exchanged arm.
If the exchange of the middle is homotopic to its reverse rel endpoints,
the resulting loop is anti-invariant. -/

noncomputable section
namespace Barratt.Reflect

open CubeMap
open scoped unitInterval

variable {N : Type} {A : Based}
abbrev Space (N : Type) (A : Based) := Rep N (A.smash A)
def flip : C(Space N A, Space N A) := post (A.exchange A)

theorem twice (x : Space N A) : flip (flip x) = x :=
  GenLoop.ext _ _ fun y => A.exchange_twice A (x y)

variable {a : Space N A}

def loop (p : Path GenLoop.const a) (m : Path a (flip a)) :
    Path (GenLoop.const : Space N A) GenLoop.const :=
  (p.trans m).trans (p.map flip.continuous).symm

def reverseMiddle (m : Path a (flip a)) : Path (flip a) a :=
  (m.map flip.continuous).cast rfl (twice a).symm

theorem symmetry (p : Path GenLoop.const a) (m : Path a (flip a))
    (h : (reverseMiddle m).Homotopic m.symm) :
    ((loop p m).map flip.continuous).Homotopic (loop p m).symm := by
  let q : Path GenLoop.const (flip a) := p.map flip.continuous
  let r : Path GenLoop.const a := (q.map flip.continuous).cast rfl (twice a).symm
  have hr : r = p := by
    apply Path.ext
    exact funext fun t => twice (p t)
  have he : (loop p m).map flip.continuous =
      (q.trans (reverseMiddle m)).trans r.symm := by
    unfold loop
    rw [Path.map_trans, Path.map_trans, Path.map_symm]
    rfl
  rw [he, hr, loop, Path.trans_symm, Path.trans_symm]
  change ((q.trans (reverseMiddle m)).trans p.symm).Homotopic
    (q.symm.symm.trans (m.symm.trans p.symm))
  rw [Path.symm_symm]
  exact (((Path.Homotopic.refl q).hcomp h).hcomp (Path.Homotopic.refl p.symm)).trans
    (Path.Homotopic.trans_assoc q m.symm p.symm)

end Barratt.Reflect

end

/-! The equatorial copy of S⁴ ∧ S⁴ in the smash of the two projective planes. -/
noncomputable section
namespace Barratt.Equator

open HopfCone Set Topology
open scoped OnePoint Quaternion

abbrev P := HP2.smash HP2

private def glue (p : S4 × S4) : Swap.U :=
  Option.map₂ Prod.mk p.1 p.2

private theorem image_eq (s : Set Swap.U) (h : ∞ ∉ s) :
    glue ⁻¹' s = Prod.map OnePoint.some OnePoint.some '' (OnePoint.some ⁻¹' s) := by
  ext ⟨x,y⟩
  constructor
  · intro hm
    cases x with
    | none => exact False.elim (h hm)
    | some a =>
      cases y with
      | none => exact False.elim (h hm)
      | some b => exact ⟨(a,b),hm,rfl⟩
  · rintro ⟨⟨a,b⟩,hm,e⟩
    rw [← e]
    exact hm

def combine : C(S4 × S4,Swap.U) := by
  refine ⟨glue, continuous_def.mpr ?_⟩
  intro s hs
  by_cases h : ∞ ∈ s
  · rw [← isClosed_compl_iff, ← preimage_compl, image_eq _ (not_not.mpr h), preimage_compl]
    exact (((OnePoint.isOpen_def.mp hs).1 h).image
      (OnePoint.continuous_coe.prodMap OnePoint.continuous_coe)).isClosed
  · rw [image_eq _ h]
    exact (OnePoint.isOpenMap_coe.prodMap OnePoint.isOpenMap_coe) _
      (OnePoint.isOpen_def.mp hs).2

theorem combine_left (y : S4) : combine (∞,y) = ∞ := rfl
theorem combine_right (x : S4) : combine (x,∞) = ∞ := by cases x <;> rfl

theorem quotient : IsQuotientMap combine := by
  apply combine.continuous.isClosedMap.isQuotientMap combine.continuous
  intro z
  cases z with
  | none => exact ⟨(∞,∞),rfl⟩
  | some p => exact ⟨(↑p.1,↑p.2),rfl⟩

private def embedFn (z : Swap.U) : P.carrier :=
  Option.elim z P.pt fun p => HP2.pair HP2 (lower ↑p.1,lower ↑p.2)

private theorem eqn (x y : S4) :
    embedFn (combine (x,y)) = HP2.pair HP2 (lower x,lower y) := by
  cases x with
  | none => exact (HP2.pair_left HP2 _).symm
  | some a =>
    cases y with
    | none => exact (HP2.pair_right HP2 _).symm
    | some b => rfl

def embed : C(Swap.U,P.carrier) := by
  refine ⟨embedFn, quotient.continuous_iff.mpr ?_⟩
  have he : embedFn ∘ combine = fun z : S4 × S4 =>
      HP2.pair HP2 (lower z.1,lower z.2) := funext fun _ => eqn _ _
  rw [he]
  fun_prop

theorem embed_combine (x y : S4) :
    embed (combine (x,y)) = HP2.pair HP2 (lower x,lower y) := eqn _ _

theorem embed_base : embed ∞ = P.pt := rfl

theorem exchange_embed (z : Swap.U) :
    (HP2.exchange HP2).f (embed z) = embed (Swap.flip z) := by cases z <;> rfl

end Barratt.Equator

end

/-!
# A concrete two-cone map δ in cubical coordinates

The first path runs along the cone on the Hopf attachment in the second
slot. The rotating equator connects its endpoint to the exchanged endpoint.
The last path runs down the exchanged cone. All three are relative to the
boundary of the eleven-dimensional cube. No choice of stable lift is used.
-/

noncomputable section
namespace Barratt.Delta

open CubeMap Equator HopfCone
open scoped unitInterval OnePoint

abbrev N := Fin 4 ⊕ Fin 7
abbrev D := Option N

def a : C((N → I),S4) := ⟨fun y => Frames.four (y ∘ Sum.inl), by fun_prop⟩
def b : C((N → I),S7) := ⟨fun y => Frames.seven (y ∘ Sum.inr), by fun_prop⟩
def equator : C((N → I),Swap.U) :=
  ⟨fun y => combine (a y,hopf (b y)), by fun_prop⟩

theorem side (y : N → I) (hy : y ∈ Cube.boundary N) : a y = ∞ ∨ b y = base7 :=
  (Cube.boundary_sum_iff.mp hy).imp (Frames.four_boundary _)
    (fun h => Subtype.ext (Frames.seven_boundary _ h))

theorem equator_side (y : N → I) (hy : y ∈ Cube.boundary N) : equator y = ∞ := by
  change combine (a y,hopf (b y)) = ∞
  rcases side y hy with h | h
  · rw [h,combine_left]
  · rw [h,hopf_base,combine_right]

def start : Rep N P :=
  ⟨embed.comp equator, by
    intro y hy
    rw [ContinuousMap.comp_apply, equator_side y hy, embed_base]⟩

def arm : Path start GenLoop.const := by
  let F : C(I × (N → I), P.carrier) :=
    ⟨fun z => HP2.pair HP2 (lower (a z.2),cone (z.1,b z.2)), by fun_prop⟩
  have hb (t : I) (y : N → I) (hy : y ∈ Cube.boundary N) : F.curry t y = P.pt := by
    change HP2.pair HP2 (lower (a y),cone (t,b y)) = _
    rcases side y hy with h | h
    · rw [h, lower_base, Based.pair_left]
    · rw [h, cone_base, Based.pair_right]
  refine { toFun := fun t => ⟨F.curry t, hb t⟩
           continuous_toFun := F.curry.continuous.subtype_mk _
           source' := GenLoop.ext _ _ ?_
           target' := GenLoop.ext _ _ ?_ }
  · intro y
    change HP2.pair HP2 (lower (a y),cone (0,b y)) = embed (combine (a y,hopf (b y)))
    rw [cone_zero, embed_combine]
  · intro y
    change HP2.pair HP2 (lower (a y),cone (1,b y)) = P.pt
    rw [cone_one, Based.pair_right]

def middle : Path start (Reflect.flip start) := by
  let F : C(I × (N → I),P.carrier) :=
    ⟨fun z => embed (Swap.rot (z.1,equator z.2)), by fun_prop⟩
  have hb (t : I) (y : N → I) (hy : y ∈ Cube.boundary N) : F.curry t y = P.pt := by
    change embed (Swap.rot (t,equator y)) = _
    rw [equator_side y hy, Swap.rot_base, embed_base]
  refine { toFun := fun t => ⟨F.curry t, hb t⟩
           continuous_toFun := F.curry.continuous.subtype_mk _
           source' := GenLoop.ext _ _ ?_
           target' := GenLoop.ext _ _ ?_ }
  · exact fun y => congrArg embed (Swap.rot_zero (equator y))
  · exact fun y => (congrArg embed (Swap.rot_one (equator y))).trans (exchange_embed _).symm

theorem middle_symmetry : (Reflect.reverseMiddle middle).Homotopic middle.symm := by
  let F : C((I × I) × (N → I),P.carrier) :=
    ⟨fun z => embed (Swap.deform (z.1,equator z.2)), by fun_prop⟩
  have hb (p : I × I) (y : N → I) (hy : y ∈ Cube.boundary N) : F.curry p y = P.pt := by
    change embed (Swap.deform ((p.1,p.2),equator y)) = _
    rw [equator_side y hy, Swap.deform_base, embed_base]
  refine ⟨{ toFun := fun p => ⟨F.curry p,hb p⟩
            continuous_toFun := F.curry.continuous.subtype_mk _
            map_zero_left := fun t => GenLoop.ext _ _ ?_
            map_one_left := fun t => GenLoop.ext _ _ ?_
            prop' := ?_ }⟩
  · exact fun y => (congrArg embed (Swap.deform_start t (equator y))).trans
      (exchange_embed _).symm
  · exact fun y => congrArg embed (Swap.deform_finish t (equator y))
  · intro s t ht
    rcases ht with ht | ht
    · subst t
      refine Eq.trans ?_ (Reflect.reverseMiddle middle).source.symm
      exact GenLoop.ext _ _ fun y =>
        (congrArg embed (Swap.deform_zero s (equator y))).trans (exchange_embed _).symm
    · change t = 1 at ht
      subst t
      refine Eq.trans ?_ (Reflect.reverseMiddle middle).target.symm
      exact GenLoop.ext _ _ fun y => congrArg embed (Swap.deform_one s (equator y))

def loop : Path (GenLoop.const : Rep N P) GenLoop.const :=
  Reflect.loop arm.symm middle

theorem loop_symmetry : (loop.map Reflect.flip.continuous).Homotopic loop.symm :=
  Reflect.symmetry arm.symm middle middle_symmetry

def delta : Rep D P := by
  refine ⟨⟨fun y => loop (y none) (y ∘ some), by fun_prop⟩, ?_⟩
  rintro y ⟨i,hi⟩
  change loop (y none) (y ∘ some) = _
  cases i with
  | none => rcases hi with h | h <;> rw [h] <;> simp
  | some i => exact (loop _).property _ ⟨i,hi⟩

def reverse (y : D → I) : D → I := Function.update y none (unitInterval.symm (y none))

/-- The exchange is represented by reflection in the outer coordinate. -/
theorem anti : ∃ H : C(I × (D → I), P.carrier),
    (∀ y, H (0,y) = (HP2.exchange HP2).f (delta y)) ∧
    (∀ y, H (1,y) = delta (reverse y)) ∧
    (∀ t y, y ∈ Cube.boundary D → H (t,y) = P.pt) := by
  obtain ⟨h⟩ := loop_symmetry
  let H : C(I × (D → I),P.carrier) :=
    ⟨fun p => h (p.1,p.2 none) (p.2 ∘ some), by fun_prop⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · intro y
    exact congrArg (fun z : Rep N P => z (y ∘ some)) (h.apply_zero (y none))
  · intro y
    have e : reverse y ∘ some = y ∘ some := by funext i; simp [reverse]
    change h (1,y none) (y ∘ some) = loop (reverse y none) (reverse y ∘ some)
    rw [h.apply_one,e]
    simp [reverse]
    rfl
  · rintro t y ⟨i,hi⟩
    change h (t,y none) (y ∘ some) = _
    cases i with
    | some i => exact (h _).property _ ⟨i,hi⟩
    | none =>
      rcases hi with hi | hi
      · rw [hi, h.eq_fst t (by left; rfl)]
        exact congrArg (fun z : Rep N P => z (y ∘ some)) (loop.map Reflect.flip.continuous).source
      · rw [hi, h.eq_fst t (by right; rfl)]
        exact congrArg (fun z : Rep N P => z (y ∘ some)) (loop.map Reflect.flip.continuous).target

end Barratt.Delta

end

/-!
# Projection of the two-cone map

Collapsing the lower cell of the second factor makes the rotating
equator and the exchanged arm constant. The remaining arm traverses
the cone from its tip to its attaching sphere.
-/

noncomputable section
namespace Barratt.DeltaCell

open CubeMap Delta Equator HopfCone
open scoped unitInterval OnePoint

variable {U : Based} (p : HP2.Map U) (hp : ∀ z, p.f (lower z) = U.pt)

def pureCell : Rep D (HP2.smash U) := by
  let F : C((D → I), (HP2.smash U).carrier) :=
    ⟨fun y => HP2.pair U (lower (a (y ∘ some)),
      p.f (cone (unitInterval.symm (y none), b (y ∘ some)))), by fun_prop⟩
  refine ⟨F, ?_⟩
  rintro y ⟨i,hi⟩
  change HP2.pair U (lower (a (y ∘ some)),
    p.f (cone (unitInterval.symm (y none), b (y ∘ some)))) = _
  cases i with
  | none =>
    rcases hi with h | h
    · rw [h, unitInterval.symm_zero, cone_one, p.base, Based.pair_right]
    · rw [h, unitInterval.symm_one, cone_zero, hp, Based.pair_right]
  | some i =>
    rcases side (y ∘ some) ⟨i,hi⟩ with h | h
    · rw [h, lower_base, Based.pair_left]
    · rw [h, cone_base, p.base, Based.pair_right]

theorem pureCell_apply (y : D → I) :
    pureCell p hp y = HP2.pair U (lower (a (y ∘ some)),
      p.f (cone (unitInterval.symm (y none), b (y ∘ some)))) := rfl

private theorem trans_read {x y z : Rep N P} (l : Path x y) (r : Path y z) (t : I) :
    (l.trans r) t = if (t : ℝ) ≤ 1/2
      then l (Set.projIcc 0 1 zero_le_one (2 * t))
      else r (Set.projIcc 0 1 zero_le_one (2 * t - 1)) := rfl

/-- Reading a concatenated path in the first cube coordinate agrees
with cube concatenation, including the clamping convention at 1/2. -/
private theorem trans_post {x y z : Rep N P} (l : Path x y) (r : Path y z)
    (f g : Rep D (HP2.smash U))
    (hl : ∀ v : D → I, (Based.smashLeft HP2 p).f (l (v none) (v ∘ some)) = f v)
    (hr : ∀ v : D → I, (Based.smashLeft HP2 p).f (r (v none) (v ∘ some)) = g v)
    (v : D → I) :
    (Based.smashLeft HP2 p).f ((l.trans r) (v none) (v ∘ some)) =
      GenLoop.transAt none f g v := by
  have tail (s : I) : Function.update v none s ∘ some = v ∘ some := by
    funext j
    simp
  rw [trans_read]
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split
  · simpa only [Function.update_self, tail] using
      hl (Function.update v none (Set.projIcc 0 1 zero_le_one (2 * v none)))
  · simpa only [Function.update_self, tail] using
      hr (Function.update v none (Set.projIcc 0 1 zero_le_one (2 * v none - 1)))

include hp in
private theorem collapse_equator (z : Swap.U) :
    (Based.smashLeft HP2 p).f (embed z) = (HP2.smash U).pt := by
  obtain ⟨⟨u,v⟩,rfl⟩ := Equator.quotient.surjective z
  rw [embed_combine]
  change HP2.pair U (lower u, p.f (lower v)) = _
  rw [hp, Based.pair_right]

theorem projected_rep :
    post (Based.smashLeft HP2 p) delta =
      GenLoop.transAt none (GenLoop.transAt none (pureCell p hp) GenLoop.const) GenLoop.const := by
  apply GenLoop.ext
  intro v
  change (Based.smashLeft HP2 p).f (loop (v none) (v ∘ some)) = _
  unfold loop Reflect.loop
  apply trans_post
  · apply trans_post
    · intro w
      exact (pureCell_apply p hp w).symm
    · intro w
      exact collapse_equator p hp (Swap.rot (w none, equator (w ∘ some)))
  · intro w
    change HP2.pair U (cone (unitInterval.symm (unitInterval.symm (w none)), b (w ∘ some)),
      p.f (lower (a (w ∘ some)))) = (HP2.smash U).pt
    rw [hp, Based.pair_right]

private theorem pause (f : Rep D (HP2.smash U)) :
    cl (GenLoop.transAt none f GenLoop.const) = cl f :=
  (HomotopyGroup.mul_spec (i := none) (p := GenLoop.const) (q := f)).symm.trans (one_mul _)

theorem projected :
    cl (post (Based.smashLeft HP2 p) delta) = cl (pureCell p hp) := by
  rw [projected_rep p hp, pause, pause]

end Barratt.DeltaCell

end
