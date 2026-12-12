import Barratt.Comparison.Detection

/-!
# Isolating bacc on the source

Project the two last HP² factors onto their upper cells. The resulting
class is represented by two independent copies of the lower cell paired
with the compressed characteristic map. This comparison is in the
homotopy group itself, with no assumption about Hurewicz coordinates.
-/

noncomputable section
namespace Barratt.ReadCell
open CubeMap Sphere UpperSlot

open scoped unitInterval

abbrev P := HP2.smash U
abbrev Left := TopA.smash V
abbrev Right := Slot.A.smash V
abbrev Target := Left.smash Right

def leftMap := Based.smashLeft TopA project
def rightMap := Based.smashLeft Slot.A project

def collapse : Cofiber.Top.Map Target :=
  Based.thenMap (Based.smashRight leftMap Block.B) (Based.smashLeft Left rightMap)

abbrev Params := I × (Block.V → I)
def first : Family Params HP2 TopA :=
  ⟨⟨fun z => q.f (Slot.mixed ((z.1.1,z.1.2 ∘ Sum.inl),z.2)), by fun_prop⟩,
    fun z => (congrArg q.f (Slot.mixed_base _ _)).trans q.base⟩

def third : Family Params U V :=
  ⟨⟨fun z => arm (z.1.2 ∘ Sum.inr,z.2), by fun_prop⟩,fun _ => arm_base _⟩

def fourth : Family (Block.V → I) U V :=
  ⟨⟨fun z => arm (z.1 ∘ Sum.inr,z.2), by fun_prop⟩,fun _ => arm_base _⟩

def left := first.smash third
def right := Block.left.smash fourth

theorem left_natural (v : Params) (x : Equator.P.carrier) :
    leftMap.f ((Based.smashRight q Slot.A).f (Block.cone.f (v,x))) =
      left.f (v,(Based.smashLeft HP2 p).f x) := by
  refine Quot.inductionOn x ?_
  rintro ⟨a,b⟩
  change TopA.pair V (q.f (Slot.mixed ((v.1,v.2 ∘ Sum.inl),a)),
    project.f (Slot.arm (v.2 ∘ Sum.inr,b))) =
    TopA.pair V (q.f (Slot.mixed ((v.1,v.2 ∘ Sum.inl),a)), arm (v.2 ∘ Sum.inr,p.f b))
  rw [natural]

theorem right_natural (v : Block.V → I) (x : Equator.P.carrier) :
    rightMap.f (Block.both.f (v,x)) = right.f (v,(Based.smashLeft HP2 p).f x) := by
  refine Quot.inductionOn x ?_
  rintro ⟨a,b⟩
  change Slot.A.pair V (Slot.arm (v ∘ Sum.inl,a),project.f (Slot.arm (v ∘ Sum.inr,b))) =
    Slot.A.pair V (Slot.arm (v ∘ Sum.inl,a),arm (v ∘ Sum.inr,p.f b))
  rw [natural]

abbrev Input := Rep Delta.D P

def l (g : Input) (s : I) (y : Block.K → I) :=
  left.f ((s,y ∘ Sum.inl),g (y ∘ Sum.inr))

def r (g : Input) (y : Block.K → I) :=
  right.f (y ∘ Sum.inl,g (y ∘ Sum.inr))

theorem ends (g : Input) (s : I) (h : s = 0 ∨ s = 1) (y : Block.K → I) :
    l g s y = Left.pt := by
  apply first.smash_left third
  intro x
  change q.f (Slot.mixed ((s,(y ∘ Sum.inl) ∘ Sum.inl),x)) = _
  rcases h with rfl | rfl
  · exact q_mixed_zero _ _
  · rw [Slot.mixed_one,q.base]

theorem l_side (g : Input) (s : I) (y : Block.K → I) (hy : y ∈ Cube.boundary Block.K) :
    l g s y = Left.pt := by
  unfold l
  rcases Cube.boundary_sum_iff.mp hy with h | h
  · rcases Cube.boundary_sum_iff.mp h with h | h
    · apply first.smash_left third
      exact fun x => (congrArg q.f (Slot.mixed_boundary s _ h x)).trans q.base
    · exact first.smash_right third (s,y ∘ Sum.inl) (arm_boundary _ h) _
  · rw [GenLoop.boundary g _ h,left.base]

theorem r_side (g : Input) (y : Block.K → I) (hy : y ∈ Cube.boundary Block.K) :
    r g y = Right.pt := by
  unfold r
  rcases Cube.boundary_sum_iff.mp hy with h | h
  · rcases Cube.boundary_sum_iff.mp h with h | h
    · exact Block.left.smash_left fourth _ (Slot.arm_boundary _ h) _
    · exact Block.left.smash_right fourth _ (arm_boundary _ h) _
  · rw [GenLoop.boundary g _ h,right.base]

def assemble : C(Input,Rep I101 Target) := by
  let F : C(Input × (I101 → I),Target.carrier) :=
    ⟨fun z => Left.pair Right (l z.1 (z.2 Relative.t) (Relative.rest z.2 ∘ Sum.inl),
      r z.1 (Relative.rest z.2 ∘ Sum.inr)), by unfold l r Relative.rest; fun_prop⟩
  have hb (g : Input) (y : I101 → I) (hy : y ∈ Cube.boundary I101) :
      F.curry g y = Target.pt := by
    change Left.pair Right (l g (y Relative.t) (Relative.rest y ∘ Sum.inl),
      r g (Relative.rest y ∘ Sum.inr)) = _
    obtain ⟨i,hi⟩ := hy
    obtain ⟨j,rfl⟩ := Glue.axes.surjective i
    rcases j with _ | (j | j)
    · rw [ends g (y Relative.t) hi, Based.pair_left]
    · rw [l_side g _ _ ⟨j,hi⟩, Based.pair_left]
    · rw [r_side g _ ⟨j,hi⟩, Based.pair_right]
  exact ⟨fun g => ⟨F.curry g,hb g⟩,F.curry.continuous.subtype_mk _⟩

theorem naturality :
    post collapse Relative.top = assemble (post (Based.smashLeft HP2 p) Delta.delta) := by
  apply GenLoop.ext
  intro y
  let x := Relative.rest y ∘ Sum.inl
  let z := Relative.rest y ∘ Sum.inr
  change Left.pair Right
    (leftMap.f ((Based.smashRight q Slot.A).f
      (Block.cone.f ((y Relative.t,x ∘ Sum.inl),Delta.delta (x ∘ Sum.inr)))),
      rightMap.f (Block.both.f (z ∘ Sum.inl,Delta.delta (z ∘ Sum.inr)))) = _
  rw [left_natural,right_natural]
  rfl

theorem assemble_eq (g f : Input) (h : cl g = cl f) :
    cl (assemble g) = cl (assemble f) := by
  have hh : GenLoop.Homotopic g f := Quotient.exact h
  obtain ⟨H⟩ := hh
  let F : C(I,Input) :=
    ⟨fun t => ⟨H.toContinuousMap.curry t, fun y hy =>
      (H.eq_fst t hy).trans (g.property y hy)⟩,H.toContinuousMap.curry.continuous.subtype_mk _⟩
  have h₀ : F 0 = g := GenLoop.ext _ _ (H.apply_zero)
  have h₁ : F 1 = f := GenLoop.ext _ _ (H.apply_one)
  apply Quotient.sound
  change GenLoop.Homotopic (assemble g) (assemble f)
  refine ⟨{ toFun := fun z => assemble (F z.1) z.2
            continuous_toFun := by fun_prop
            map_zero_left := fun y => by rw [h₀]; rfl
            map_one_left := fun y => by rw [h₁]; rfl
            prop' := fun t y hy =>
              ((assemble (F t)).property y hy).trans ((assemble g).property y hy).symm }⟩

def basic : Rep I101 Target := assemble (DeltaCell.pureCell p p_lower)

theorem projected : induced I101 collapse (cl Relative.top) = cl basic := by
  rw [induced_cl,naturality]
  exact assemble_eq _ _ (DeltaCell.projected p p_lower)

end Barratt.ReadCell

end

/-! The characteristic map from the product of the four distinguished
spheres to the projected target. Its two HP² bottom factors use the
embedded projective line. Its two quotient factors use the based Hopf
cone, with the attaching sphere collapsed. -/

noncomputable section
namespace Barratt.CellMap
open UpperSlot
open scoped unitInterval OnePoint

abbrev S4 : Based := ⟨HopfCone.S4,∞⟩
abbrev S7 : Based := ⟨HopfCone.S7,HopfCone.base7⟩

def low : S4.Map HP2 := ⟨HopfCone.lower,HopfCone.lower_base⟩
def high : S7.sus.Map U := by
  let f : C(I × S7.carrier,U.carrier) := p.f.comp HopfCone.cone
  have side (z : I × S7.carrier) (h : z.1 = 0 ∨ z.1 = 1 ∨ z.2 = S7.pt) : f z = U.pt := by
    change p.f (HopfCone.cone (z.1,z.2)) = U.pt
    rcases h with h | h | h
    · rw [h,HopfCone.cone_zero,p_lower]
    · rw [h,HopfCone.cone_one,p.base]
    · rw [h]
      exact (congrArg p.f (HopfCone.cone_base z.1)).trans p.base
  refine ⟨⟨Quot.lift f (fun a b h => (side a h.1).trans (side b h.2).symm),
    continuous_quot_lift _ f.continuous⟩, ?_⟩
  exact side (0,S7.pt) (.inl rfl)

theorem high_apply (t : I) (z : S7.carrier) :
    high.f (S7.meridian (t,z)) = p.f (HopfCone.cone (t,z)) := rfl

abbrev B := (S1.sus.smash S4).susp 18
abbrev A := (S1.smash S4).susp 18
abbrev Cc := (S1.smash S7.sus).susp 18
abbrev Source := (B.smash Cc).smash (A.smash Cc)

def b : B.Map TopA := Based.suspMap (Based.smashLeft S1.sus low) 18
def a : A.Map Slot.A := Based.suspMap (Based.smashLeft S1 low) 18
def c : Cc.Map V := Based.suspMap (Based.smashLeft S1 high) 18

def product {D E F G : Based} (u : D.Map E) (v : F.Map G) :
    (D.smash F).Map (E.smash G) :=
  Based.thenMap (Based.smashRight u F) (Based.smashLeft E v)

theorem product_pair {D E F G : Based} (u : D.Map E) (v : F.Map G)
    (x : D.carrier) (y : F.carrier) :
    (product u v).f (D.pair F (x,y)) = E.pair G (u.f x,v.f y) := rfl

def characteristic : Source.Map ReadCell.Target := product (product b c) (product a c)

theorem b_apply (x : Fin 18 → I) (z : S1.sus.carrier) (u : S4.carrier) :
    b.f (Slot.suspended (S1.sus.smash S4) 18 (x,S1.sus.pair S4 (z,u))) =
      Slot.suspended (S1.sus.smash HP2) 18 (x,S1.sus.pair HP2 (z,HopfCone.lower u)) :=
  Slot.suspended_natural (Based.smashLeft S1.sus low) 18 _ _

theorem a_apply (x : Fin 18 → I) (z : S1.carrier) (u : S4.carrier) :
    a.f (Slot.suspended (S1.smash S4) 18 (x,S1.pair S4 (z,u))) =
      Slot.suspended (S1.smash HP2) 18 (x,S1.pair HP2 (z,HopfCone.lower u)) :=
  Slot.suspended_natural (Based.smashLeft S1 low) 18 _ _

theorem c_apply (x : Fin 18 → I) (z : S1.carrier) (t : I) (u : S7.carrier) :
    c.f (Slot.suspended (S1.smash S7.sus) 18 (x,S1.pair S7.sus (z,S7.meridian (t,u)))) =
      Slot.suspended (S1.smash U) 18 (x,S1.pair U (z,p.f (HopfCone.cone (t,u)))) :=
  Slot.suspended_natural (Based.smashLeft S1 high) 18 _ _

end Barratt.CellMap

end

/-! Compact Hausdorff source of the characteristic cube. -/
noncomputable section
namespace Barratt.CellMap

private def Nice (D : Based) := CompactSpace D.carrier ∧ T2Space D.carrier

private theorem Nice.smash {D E : Based} (d : Nice D) (e : Nice E) :
    Nice (D.smash E) := by
  letI := d.1
  letI := d.2
  letI := e.1
  letI := e.2
  exact ⟨D.smash_compact E,D.smash_t2 E⟩

private theorem Nice.susp {D : Based} (d : Nice D) (n : Nat) :
    Nice (D.susp n) := by
  letI := d.1
  letI := d.2
  exact ⟨D.susp_compact n,D.susp_t2 n⟩

private theorem nice : Nice Source := by
  have s : Nice S1 := by change CompactSpace Circle ∧ T2Space Circle; constructor <;> infer_instance
  have h : Nice S4 := by
    change CompactSpace HopfCone.S4 ∧ T2Space HopfCone.S4
    constructor <;> infer_instance
  have k : Nice S7 := by
    change CompactSpace HopfCone.S7 ∧ T2Space HopfCone.S7
    constructor <;> infer_instance
  have hc : Nice Cc := (s.smash (k.susp 1)).susp 18
  have hb : Nice B := ((s.susp 1).smash h).susp 18
  have ha : Nice A := (s.smash h).susp 18
  exact (hb.smash hc).smash (ha.smash hc)

theorem source_t2 : T2Space Source.carrier := nice.2

end Barratt.CellMap

end
