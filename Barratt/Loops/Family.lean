import Barratt.Topology.Unslice
import Barratt.Topology.Induced

noncomputable section
namespace Barratt
open Sphere CubeMap

/-- Postcomposition on based loops. -/
def loopMap {D E : Based} (u : D.Map E) : (loops D).Map (loops E) where
  f := ⟨fun p => (Path.map (p : Path D.pt D.pt) u.f.continuous).cast
               u.base.symm u.base.symm, by
    apply Path.continuous_uncurry_iff.1
    change Continuous (fun pt : Path D.pt D.pt × _ => u.f (pt.1 pt.2))
    fun_prop⟩
  base := by
    apply Path.ext
    exact funext fun _ => u.base

theorem adjoint_natural {D E : Based} (u : D.Map E)
    (x : HomotopyGroup.Pi 102 D.carrier D.pt) :
    induced I101 (loopMap u) (adjointHom D x) =
    adjointHom E (induced (Fin 102) u x) := by
  refine Quotient.inductionOn x ?_
  intro f
  change cl (post (loopMap u) (adjoint f)) = cl (adjoint (post u f))
  apply congrArg cl
  apply GenLoop.ext
  intro y
  apply Path.ext
  rfl

end Barratt

end

/-! Loop families and their classes in the fundamental group of a mapping space.
The opposite group lets us read words in order of traversal. -/
noncomputable section
namespace Barratt
open scoped unitInterval
open MulOpposite

abbrev LoopFam (T : Type) [TopologicalSpace T] (D : Based) := C(T,Path D.pt D.pt)

namespace LoopFam
variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {D E : Based}

def unit (T : Type) [TopologicalSpace T] (D : Based) : LoopFam T D :=
  ContinuousMap.const _ (Path.refl D.pt)

def mul (f g : LoopFam T D) : LoopFam T D := ⟨fun x => (f x).trans (g x),by fun_prop⟩
def inv (f : LoopFam T D) : LoopFam T D := ⟨fun x => (f x).symm,Path.continuous_symm.comp f.continuous⟩
def push (u : D.Map E) (f : LoopFam T D) : LoopFam T E := (loopMap u).f.comp f

theorem mul_apply (f g : LoopFam T D) (x : T) : mul f g x = (f x).trans (g x) := rfl
theorem inv_apply (f : LoopFam T D) (x : T) : inv f x = (f x).symm := rfl

theorem push_mul (u : D.Map E) (f g : LoopFam T D) :
    push u (mul f g) = mul (push u f) (push u g) := by
  apply ContinuousMap.ext
  intro x
  apply Path.ext
  funext t
  change u.f (((f x).trans (g x)) t) = ((push u f x).trans (push u g x)) t
  rw [Path.trans_apply,Path.trans_apply]
  split <;> rfl

theorem push_inv (u : D.Map E) (f : LoopFam T D) : push u (inv f) = inv (push u f) := by
  apply ContinuousMap.ext
  intro x
  apply Path.ext
  rfl

theorem mul_base {f g : LoopFam T D} {x : T}
    (hf : f x = Path.refl D.pt) (hg : g x = Path.refl D.pt) : mul f g x = Path.refl D.pt := by
  rw [mul_apply,hf,hg]
  apply Path.ext
  funext t
  rw [Path.trans_apply]
  split <;> rfl

theorem inv_base {f : LoopFam T D} {x : T} (hf : f x = Path.refl D.pt) :
    inv f x = Path.refl D.pt := by
  rw [inv_apply,hf]
  rfl

def track (f : LoopFam T D) :
    Path (ContinuousMap.const T D.pt) (ContinuousMap.const T D.pt) where
  toFun t := ⟨fun x => f x t,by fun_prop⟩
  continuous_toFun := by
    exact (show C(I × T,D.carrier) from ⟨fun p => f p.2 p.1,by fun_prop⟩).curry.continuous
  source' := ContinuousMap.ext fun x => (f x).source
  target' := ContinuousMap.ext fun x => (f x).target

abbrev G (T : Type) [TopologicalSpace T] (D : Based) :=
  (FundamentalGroup C(T,D.carrier) (ContinuousMap.const T D.pt))ᵐᵒᵖ

def cls (f : LoopFam T D) : G T D :=
  op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (track f)))

@[simp] theorem cls_unit : cls (unit T D) = (1 : G T D) := rfl

@[simp] theorem cls_mul (f g : LoopFam T D) : cls (mul f g) = cls f * cls g := by
  have h : track (mul f g) = (track f).trans (track g) := by
    apply Path.ext
    funext t
    apply ContinuousMap.ext
    intro x
    change ((f x).trans (g x)) t = (((track f).trans (track g)) t) x
    rw [Path.trans_apply,Path.trans_apply]
    split <;> rfl
  unfold cls
  rw [h]
  rfl

@[simp] theorem cls_inv (f : LoopFam T D) : cls (inv f) = (cls f)⁻¹ := by
  have h : track (inv f) = (track f).symm := by apply Path.ext; rfl
  unfold cls
  rw [h]
  rfl

theorem cls_of_homotopic {f g : LoopFam T D} (h : f.Homotopic g) : cls f = cls g := by
  change op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (track f))) =
    op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (track g)))
  apply congrArg op
  apply congrArg FundamentalGroup.fromPath
  rw [Path.Homotopic.Quotient.eq]
  obtain ⟨H⟩ := h
  let w : C((I × I) × T,D.carrier) := ⟨fun p => H (p.1.1,p.2) p.1.2,by fun_prop⟩
  refine ⟨{ toFun := w.curry
            continuous_toFun := w.curry.continuous
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t
    exact ContinuousMap.ext fun x => congrArg (fun p : Path D.pt D.pt => p t) (H.apply_zero x)
  · intro t
    exact ContinuousMap.ext fun x => congrArg (fun p : Path D.pt D.pt => p t) (H.apply_one x)
  · rintro s t (rfl|rfl)
    · exact ContinuousMap.ext fun x => (H (s,x)).source.trans (f x).source.symm
    · exact ContinuousMap.ext fun x => (H (s,x)).target.trans (f x).target.symm

theorem homotopic_of_cls [LocallyCompactSpace T] {f g : LoopFam T D}
    (h : cls f = cls g) : f.Homotopic g := by
  have eq : Path.Homotopic.Quotient.mk (track f) = Path.Homotopic.Quotient.mk (track g) :=
    congrArg unop h
  rw [Path.Homotopic.Quotient.eq] at eq
  obtain ⟨H⟩ := eq
  let L : I × T → Path D.pt D.pt := fun p =>
    { toFun := fun t => H (p.1,t) p.2
      continuous_toFun := by fun_prop
      source' := congrArg (fun k : C(T,D.carrier) => k p.2) (H.source p.1)
      target' := congrArg (fun k : C(T,D.carrier) => k p.2) (H.target p.1) }
  refine ⟨{ toFun := L, continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_ }⟩
  · apply Path.continuous_uncurry_iff.mp
    change Continuous fun p : (I × T) × I => H (p.1.1,p.2) p.1.2
    fun_prop
  · intro x
    apply Path.ext
    exact funext fun t => congrArg (fun k : C(T,D.carrier) => k x) (H.apply_zero t)
  · intro x
    apply Path.ext
    exact funext fun t => congrArg (fun k : C(T,D.carrier) => k x) (H.apply_one t)

theorem cls_comp {f g : LoopFam T D} [LocallyCompactSpace T]
    (h : cls f = cls g) (k : C(S,T)) : cls (f.comp k) = cls (g.comp k) :=
  cls_of_homotopic ((homotopic_of_cls h).comp (ContinuousMap.Homotopic.refl k))

end LoopFam
end Barratt

end
