import Barratt.Loops.Retrace
import Barratt.Sphere.Glue

/-! Taking the quotient by the fat wedge, also for one-parameter families. -/
noncomputable section
namespace Barratt.FourQuot
open Slot Samelson Balanced Topology
open scoped unitInterval
attribute [local instance] A_compact A_t2 Y_compact Y_t2

variable {D E : Based}

private def choose (z : (Domain D).carrier) : P D :=
  (pack_surjective D A A A z).choose

private theorem right (z : (Domain D).carrier) : π₄ D (choose z) = z :=
  (pack_surjective D A A A z).choose_spec

private theorem recover (f : P D → E.carrier) (h : ∀ p, wedge p → f p = E.pt)
    (p : P D) : f (choose (π₄ D p)) = f p := by
  rcases pack_eq (right (π₄ D p)) with e | ⟨a,b⟩
  · rw [e]
  · rw [h _ a,h _ b]

variable [CompactSpace D.carrier] [T2Space D.carrier]

def descend (f : C(P D,E.carrier)) (h : ∀ p, wedge p → f p = E.pt) :
    (Domain D).Map E where
  f := ⟨fun z => f (choose z),by
    letI : T2Space (Domain D).carrier := four_t2
    have q := IsQuotientMap.of_surjective_continuous
      (pack_surjective D A A A) (π₄ D).continuous
    exact q.continuous_iff.mpr (f.continuous.congr fun p => (recover f h p).symm)⟩
  base := by
    let p : P D := (D.pt,A.pt,A.pt,A.pt)
    have hp : wedge p := .inl rfl
    change f (choose (Domain D).pt) = E.pt
    rw [← pack_base p hp]
    exact (recover f h p).trans (h p hp)

theorem descend_pack (f : C(P D,E.carrier)) (h : ∀ p, wedge p → f p = E.pt)
    (p : P D) : (descend f h).f (π₄ D p) = f p := recover f h p

def param (H : C(I × P D,E.carrier)) (h : ∀ t p, wedge p → H (t,p) = E.pt) :
    C(I × (Domain D).carrier,E.carrier) :=
  ⟨fun z => H (z.1,choose z.2),by
    letI : T2Space (Domain D).carrier := four_t2
    let q := fun z : I × P D => (z.1,π₄ D z.2)
    have hq : IsQuotientMap q := by
      apply IsQuotientMap.of_surjective_continuous _ (by unfold q; fun_prop)
      exact fun z => ⟨(z.1,choose z.2),Prod.ext rfl (right z.2)⟩
    exact hq.continuous_iff.mpr (H.continuous.congr fun z =>
      (recover (fun p => H (z.1,p)) (h z.1) z.2).symm)⟩

theorem param_pack (H : C(I × P D,E.carrier)) (h : ∀ t p, wedge p → H (t,p) = E.pt)
    (t : I) (p : P D) : param H h (t,π₄ D p) = H (t,p) :=
  recover (fun z => H (t,z)) (h t) p

theorem homotopy (f g : (Domain D).Map E)
    (h : (f.f.comp (π₄ D)).HomotopicRel (g.f.comp (π₄ D)) {x | wedge x}) :
    f.f.HomotopicRel g.f {(Domain D).pt} := by
  obtain ⟨H⟩ := h
  have hw (t : I) (p : P D) (hp : wedge p) : H (t,p) = E.pt := by
    exact (H.prop t p hp).trans ((congrArg f.f (pack_base p hp)).trans f.base)
  let K := param (E := E) H.toContinuousMap hw
  refine ⟨{ toFun := K, continuous_toFun := K.continuous
            map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
  · intro x
    exact (H.apply_zero (choose x)).trans (congrArg f.f (right x))
  · intro x
    exact (H.apply_one (choose x)).trans (congrArg g.f (right x))
  · intro t x hx
    have he : x = (Domain D).pt := hx
    subst x
    let p : P D := (D.pt,A.pt,A.pt,A.pt)
    have hp : wedge p := .inl rfl
    change K (t,(Domain D).pt) = f.f (Domain D).pt
    rw [f.base,← pack_base p hp]
    exact (param_pack (E := E) _ hw t p).trans (hw t p hp)

end Barratt.FourQuot

end

/-! Evaluation of a based loop word on the concrete map φ. -/
noncomputable section
namespace Barratt.LoopEval
open Slot Samelson Sphere CubeMap LoopFam FourFaces
open scoped unitInterval
attribute [local instance] A_compact A_t2

variable {E : Based}

abbrev Map (E : Based) := Phi.Four.Map (loops E)

def pull (f : Map E) : LoopFam (P A) E := f.f.comp (π₄ A)

def prod (f g : Map E) : Map E where
  f := mul (D := E) f.f g.f
  base := mul_base (D := E) (f := f.f) (g := g.f) (x := Phi.Four.pt) f.base g.base

def neg (f : Map E) : Map E where
  f := inv (D := E) f.f
  base := inv_base (D := E) (f := f.f) (x := Phi.Four.pt) f.base

def value (f : Map E) : HomotopyGroup I101 E.carrier E.pt := cl (Glue.run f)

theorem pull_wedge (f : Map E) : ∀ x ∈ FourFaces.W A, pull f x = Path.refl E.pt :=
  fun x hx => (congrArg f.f (Balanced.pack_base x hx)).trans f.base

theorem equal (f g : Map E) (h : cls (pull f) = cls (pull g)) : value f = value g := by
  obtain ⟨H⟩ := FourQuot.homotopy (D := A) (E := loops E) f g
    (rel (pull_wedge f) (pull_wedge g) h)
  apply Slice.eval_equal
  apply Quotient.sound
  change GenLoop.Homotopic (post f Phi.phi) (post g Phi.phi)
  refine ⟨{ toFun := fun p => H (p.1,Phi.phi p.2)
            continuous_toFun := by fun_prop
            map_zero_left := fun y => H.apply_zero _
            map_one_left := fun y => H.apply_one _
            prop' := fun t y hy => H.eq_fst t ?_ }⟩
  exact GenLoop.boundary Phi.phi _ hy

private def rest (y : I101 → I) : Phi.N → I := fun i => y (Glue.axes (some i))

private theorem run_apply (f : Map E) (y : I101 → I) :
    Glue.run f y = (f.f (Phi.phi (rest y)) : Path E.pt E.pt) (y (Glue.axes none)) := rfl

private theorem update (y : I101 → I) (t : I) :
    rest (Function.update y (Glue.axes none) t) = rest y := by
  funext i
  simp [rest]

theorem run_prod (f g : Map E) :
    Glue.run (prod f g) = GenLoop.transAt (Glue.axes none) (Glue.run f) (Glue.run g) := by
  apply GenLoop.ext
  intro y
  rw [run_apply]
  change ((f.f (Phi.phi (rest y)) : Path E.pt E.pt).trans
    (g.f (Phi.phi (rest y)))) (y (Glue.axes none)) = _
  rw [trans_eq]
  simp only [GenLoop.transAt,GenLoop.coe_copy,run_apply,update,Function.update_self]
  rfl

theorem value_prod (f g : Map E) : value (prod f g) = value f * value g := by
  letI : Nontrivial I101 := ⟨dir,⟨2,by decide⟩,by decide⟩
  unfold value
  rw [run_prod,mul_comm]
  exact (HomotopyGroup.mul_spec (i := Glue.axes none)).symm

theorem value_neg (f : Map E) : value (neg f) = (value f)⁻¹ := by
  have he : Glue.run (neg f) = GenLoop.symmAt (Glue.axes none) (Glue.run f) := by
    apply GenLoop.ext
    intro y
    have e : rest (fun j => if j = Glue.axes none then σ (y (Glue.axes none)) else y j) =
        rest y := by funext i; simp [rest]
    simp only [GenLoop.symmAt,GenLoop.coe_copy,run_apply,e,if_true]
    rfl
  unfold value
  rw [he]
  exact (HomotopyGroup.inv_spec (i := Glue.axes none)).symm

theorem fixed_outer (f : Map E) : value (Based.thenMap Phi.outer f) = value f :=
  Slice.eval_equal Glue.axes (congrArg (induced Phi.N f) Phi.fixed_outer)

theorem fixed_inner (f : Map E) : value (Based.thenMap Phi.inner f) = value f :=
  Slice.eval_equal Glue.axes (congrArg (induced Phi.N f) Phi.fixed_inner)

theorem cls_prod (f g : Map E) :
    cls (pull (prod f g)) = cls (pull f) * cls (pull g) := cls_mul (pull f) (pull g)

theorem cls_neg (f : Map E) : cls (pull (neg f)) = (cls (pull f))⁻¹ := cls_inv (pull f)

end Barratt.LoopEval

end

/-! The four-letter construction on the actual loop space of the target.
No topological group structure on the target is assumed. -/
noncomputable section
namespace Barratt.LoopSamelson
open Slot Samelson FourFaces LoopFam LoopEval Sphere
open scoped unitInterval
attribute [local instance] A_compact A_t2 Y_compact Y_t2

variable {E D : Based}

def descend [CompactSpace D.carrier] [T2Space D.carrier] (k : PointCollar D)
    (f : LoopFam (P D) E) : (Domain D).Map (loops E) :=
  FourQuot.descend (D := D) (E := loops E) (normalize k f) (on_wedge k f)

theorem descend_pack [CompactSpace D.carrier] [T2Space D.carrier] (k : PointCollar D)
    (f : LoopFam (P D) E) (x : P D) :
    (descend k f).f (π₄ D x) = normalize k f x :=
  FourQuot.descend_pack (D := D) (E := loops E) _ (on_wedge k f) x

theorem pull_descend (f : LoopFam (P A) E) :
    pull (descend Collar.slot f) = normalize Collar.slot f :=
  ContinuousMap.ext (descend_pack Collar.slot f)

def mixedWord (v : D.Map (loops E)) (u : A.Map (loops E)) : LoopFam (P D) E :=
  left (letter v (first D)) (letter u (second D)) (letter u (third D)) (letter u (fourth D))

variable (u : A.Map (loops E))

def ell : LoopEval.Map E := descend Collar.slot (mixedWord u u)
def ell34 : LoopEval.Map E := descend Collar.slot (left (a u) (b u) (d u) (c u))
def middle : LoopEval.Map E := descend Collar.slot (splitPair (a u) (b u) (c u) (d u))

private theorem normL : cls (pull (ell u)) = cls (left (a u) (b u) (c u) (d u)) := by
  rw [ell,pull_descend]
  apply cls_normalize
  change cls ((left (a u) (b u) (c u) (d u)).comp (first A).drop) = 1
  all_goals
    simp only [mixedWord,left,comm_comp,comm_cls]
    first
    | rw [drop_a]; simp
    | rw [drop_b]; simp
    | rw [drop_c]; simp
    | rw [drop_d]; simp

private theorem norm34 :
    cls (pull (ell34 u)) = cls (left (a u) (b u) (d u) (c u)) := by
  rw [ell34,pull_descend]
  apply cls_normalize
  all_goals
    simp only [left,comm_comp,comm_cls,drop_a,drop_b,drop_c,drop_d]
    simp

private theorem normM :
    cls (pull (middle u)) = cls (splitPair (a u) (b u) (c u) (d u)) := by
  rw [middle,pull_descend]
  apply cls_normalize
  all_goals
    simp only [splitPair,comm_comp,comm_cls,drop_a,drop_b,drop_c,drop_d]
    simp

def outer : C(P A,P A) := ⟨fun p => (p.2.1,p.1,p.2.2.2,p.2.2.1),by fun_prop⟩
def inner : C(P A,P A) := ⟨fun p => (p.2.2.1,p.2.2.2,p.1,p.2.1),by fun_prop⟩

private theorem normOuter :
    cls (pull (Based.thenMap Phi.outer (ell u))) = cls (left (b u) (a u) (d u) (c u)) :=
  cls_comp (normL u) outer

private theorem normInner :
    cls (pull (Based.thenMap Phi.inner (middle u))) =
      cls (splitPair (c u) (d u) (a u) (b u)) :=
  cls_comp (normM u) inner

theorem skewM : LoopEval.value (Based.thenMap Phi.inner (middle u)) =
    (LoopEval.value (middle u))⁻¹ := by
  rw [← LoopEval.value_neg]
  apply LoopEval.equal
  rw [normInner,cls_neg,normM,splitPair_cls,splitPair_cls]
  exact Cohen.antiM _ _ _ _

variable [T2Space E.carrier]

theorem skewL : LoopEval.value (Based.thenMap Phi.outer (ell u)) =
    (LoopEval.value (ell34 u))⁻¹ := by
  rw [← LoopEval.value_neg]
  apply LoopEval.equal
  rw [normOuter,cls_neg,norm34,left_cls,left_cls]
  exact (relations u).antiL

theorem jacobi : LoopEval.value (middle u) =
    LoopEval.value (ell u) * (LoopEval.value (ell34 u))⁻¹ := by
  rw [← LoopEval.value_neg,← LoopEval.value_prod]
  apply LoopEval.equal
  rw [normM,cls_prod,cls_neg,normL,norm34,splitPair_cls,left_cls,left_cls]
  exact (relations u).jacobi

def bracket (v : A.Map (loops SigmaA)) [T2Space SigmaA.carrier] : Sphere.Bracket where
  ell := Glue.run (ell v)
  l34 := LoopEval.value (ell34 v)
  lBoth := LoopEval.value (Based.thenMap Phi.outer (ell v))
  m := LoopEval.value (middle v)
  mSwap := LoopEval.value (Based.thenMap Phi.inner (middle v))
  antiL := skewL v
  fixedL := LoopEval.fixed_outer _
  jacobi := jacobi v
  antiM := skewM v
  fixedM := LoopEval.fixed_inner _

end Barratt.LoopSamelson

end
