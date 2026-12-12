import Barratt.Sphere.Ordered

/-! Control of ordered evaluation during the normalization of a commutator.
Four nonzero evaluations must use all four input meridians. -/
noncomputable section
namespace Barratt.Hit
open Slot Samelson Bands
open scoped unitInterval

abbrev Params := P Y
def dead : Set Params :=
  {x | q.f x.1 = TopA.pt ∨ x.2.1 = A.pt ∨ x.2.2.1 = A.pt ∨ x.2.2.2 = A.pt}

def letter (x : Params) : Ix → Y.carrier
  | 0 => x.1
  | 1 => inc.f x.2.1
  | 2 => inc.f x.2.2.1
  | 3 => inc.f x.2.2.2

def arc (x : Params) (i : Ix) (t : I) := Y.meridian (t,letter x i)

def inside (x : Params) (u : X.carrier) := ∃ i t, u = arc x i t

theorem base_inside (x : Params) : inside x X.pt :=
  ⟨0,0,(Y.meridian_base 0 _ (.inl rfl)).symm⟩

theorem inside_mono {x y : Params} {u : X.carrier} (h : inside x u)
    (e : ∀ i, letter x i = Y.pt ∨ letter x i = letter y i) : inside y u := by
  obtain ⟨i,t,rfl⟩ := h
  rcases e i with h|h
  · rw [show arc x i t = X.pt from Y.meridian_base _ _ (.inr (.inr h))]
    exact base_inside y
  · exact ⟨i,t,by unfold arc; rw [h]⟩

theorem missing {x : Params} (h : x ∈ dead) :
    (∀ i, q.f (letter x i) = TopA.pt) ∨ ∃ i, letter x i = Y.pt := by
  rcases h with h|h|h|h
  · left
    intro i
    fin_cases i
    · exact h
    all_goals exact Cofiber.q_kill _
  · exact .inr ⟨1,(congrArg inc.f h).trans inc.base⟩
  · exact .inr ⟨2,(congrArg inc.f h).trans inc.base⟩
  · exact .inr ⟨3,(congrArg inc.f h).trans inc.base⟩

theorem distinct {x : Params} {r : Ix → Ix} {u : Ix → I}
    (h : ∀ i, (view i).f (arc x (r i) (u i)) ≠ X.pt) :
    Function.Injective r := by
  intro i j e
  by_contra hn
  rcases disjoint Z hn (letter x (r i)) with he|he
  · exact h i (Y.meridian_base (u i) _ (.inr (.inr he)))
  · rw [e] at he
    exact h j (Y.meridian_base (u j) _ (.inr (.inr he)))

theorem first_pinched (x : Params) (i : Ix) (t : I)
    (h : q.f (letter x i) = TopA.pt) : pinch.f ((view 0).f (arc x i t)) = Q.pt :=
  TopA.meridian_base t (q.f ((slot 0).f (letter x i)))
    (.inr (.inr ((q_band 0 1 _).trans (by rw [h]; exact (band Ztop 0 1).base))))

theorem last_letter {x : Params} {i : Ix} {t : I}
    (h : pinch.f ((view 0).f (arc x i t)) ≠ Q.pt) : i = 0 := by
  fin_cases i
  · rfl
  all_goals exact False.elim (h (first_pinched x _ _ (Cofiber.q_kill _)))

theorem join_inside {x : Params} (hx : x ∈ dead) (z : Tuple)
    (hz : ∀ i, inside x (z i)) :
    join (fun i => (view i).f (z i)) = Target.pt := by
  choose r u hu using hz
  have he : z = fun i => arc x (r i) (u i) := funext hu
  subst z
  rcases missing hx with ha|⟨j,hj⟩
  · exact join_first _ (first_pinched x _ _ (ha _))
  · by_cases h : ∀ i, (view i).f (arc x (r i) (u i)) ≠ X.pt
    · obtain ⟨i,hi⟩ := (Finite.injective_iff_surjective.mp (distinct h)) j
      exact False.elim (h i ((congrArg (view i).f
        (Y.meridian_base _ _ (.inr (.inr ((congrArg (letter x) hi).trans hj))))).trans
          (view i).base))
    · push Not at h
      obtain ⟨i,hi⟩ := h
      exact join_zero _ i hi

theorem test_inside {x : Params} (hx : x ∈ dead) {p : Loop} (hp : ∀ t, inside x (p t)) :
    testLoop p = GenLoop.const := by
  apply GenLoop.ext
  intro t
  change read p t = Target.pt
  unfold read; split
  · exact join_inside hx (fun i => p (t i)) (fun _ => hp _)
  · rfl

theorem raw_inside (x : Params) (t : I) : inside x (Actual.rawMixed x t) := by
  have hc {f g : LoopFam Params X} (a : ∀ s, inside x (f x s)) (b : ∀ s, inside x (g x s)) :
      ∀ s, inside x (LoopFam.comm f g x s) := by
    intro s
    simp only [LoopFam.comm,LoopFam.mul_apply,LoopFam.inv_apply,Path.trans_apply,
      Path.symm_apply,Function.comp_apply]
    split_ifs <;> first | exact a _ | exact b _
  unfold Actual.rawMixed LoopSamelson.mixedWord LoopFam.left
  exact hc (hc (hc (fun s => ⟨0,s,rfl⟩) (fun s => ⟨1,s,rfl⟩))
    (fun s => ⟨2,s,rfl⟩)) (fun s => ⟨3,s,rfl⟩) t

end Barratt.Hit

end

/-! Loops in the subspace of maps whose values stay on the four
specified meridians. Equality of their classes yields a homotopy
with the same constraint, even along the entire fat wedge. -/
noncomputable section
namespace Barratt.Hit
open LoopFam MulOpposite
open scoped unitInterval commutatorElement

abbrev Family := LoopFam Params X
def Safe (f : Family) : Prop := ∀ x t, inside x (f x t)
abbrev Sections := {u : C(Params,X.carrier) // ∀ x, inside x (u x)}
def origin : Sections := ⟨ContinuousMap.const _ X.pt,base_inside⟩
abbrev Tracked := (FundamentalGroup Sections origin)ᵐᵒᵖ

namespace Safe
variable {f g : Family}

def trace (h : Safe f) : Path origin origin where
  toFun t := ⟨track f t,fun x => h x t⟩
  continuous_toFun := (track f).continuous.subtype_mk _
  source' := Subtype.ext (track f).source
  target' := Subtype.ext (track f).target

def value (h : Safe f) : Tracked :=
  op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk h.trace))

theorem mul (a : Safe f) (b : Safe g) : Safe (LoopFam.mul f g) := by
  intro x t
  rw [mul_apply,Path.trans_apply]; split
  · exact a x _
  · exact b x _

theorem inv (a : Safe f) : Safe (LoopFam.inv f) :=
  fun x t => a x (unitInterval.symm t)

theorem comm (a : Safe f) (b : Safe g) : Safe (LoopFam.comm f g) :=
  (a.mul b).mul (b.mul a).inv

theorem product (a : Safe f) (b : Safe g) : (a.mul b).value = a.value * b.value := by
  have he : (a.mul b).trace = a.trace.trans b.trace := by
    apply Path.ext
    funext t
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    change ((f x).trans (g x)) t = (a.trace.trans b.trace t).val x
    rw [Path.trans_apply,Path.trans_apply]; split <;> rfl
  unfold value
  rw [he]
  rfl

theorem inverse (a : Safe f) : a.inv.value = a.value⁻¹ := by
  have he : a.inv.trace = a.trace.symm := by apply Path.ext; rfl
  unfold value
  rw [he]
  rfl

theorem bracket (a : Safe f) (b : Safe g) :
    (a.comm b).value = ⁅a.value,b.value⁆ := by
  change ((a.mul b).mul (b.mul a).inv).value = _
  rw [product (a.mul b) (b.mul a).inv,product a b,inverse (b.mul a),product b a]
  simp [commutatorElement_def,mul_assoc]

theorem trivial (a : Safe f) (h : ∀ x, f x = Path.refl X.pt) : a.value = 1 := by
  have e : f = unit Params X := ContinuousMap.ext h
  subst f
  rfl

attribute [local instance] Samelson.A_compact Samelson.A_t2 Y_compact Y_t2

theorem path (a : Safe f) (b : Safe g) (e : a.value = b.value) :
    ∃ p : Path f g, ∀ s, Safe (p s) := by
  have he : Path.Homotopic.Quotient.mk a.trace = Path.Homotopic.Quotient.mk b.trace :=
    congrArg unop e
  rw [Path.Homotopic.Quotient.eq] at he
  obtain ⟨H⟩ := he
  let L : I × Params → Loop := fun p =>
    { toFun := fun t => (H (p.1,t)).val p.2
      continuous_toFun := by fun_prop
      source' := congrArg (fun k : Sections => k.val p.2) (H.source p.1)
      target' := congrArg (fun k : Sections => k.val p.2) (H.target p.1) }
  have hc : Continuous L := by
    apply Path.continuous_uncurry_iff.mp
    change Continuous fun p : (I × Params) × I => (H (p.1.1,p.2)).val p.1.2
    fun_prop
  let k : C(I,Family) := (show C(I × Params,Loop) from ⟨L,hc⟩).curry
  refine ⟨⟨k,?_,?_⟩,fun s x t => (H (s,t)).property x⟩
  · apply ContinuousMap.ext
    intro x
    apply Path.ext
    exact funext fun t => congrArg (fun k : Sections => k.val x) (H.apply_zero t)
  · apply ContinuousMap.ext
    intro x
    apply Path.ext
    exact funext fun t => congrArg (fun k : Sections => k.val x) (H.apply_one t)

end Safe
end Barratt.Hit

end
