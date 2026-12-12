import Barratt.Fold.Sweep

/-! Sliding a map into the cone contracts the endomorphism induced by F.
A second deformation frees the first half of each cone segment. -/
noncomputable section
namespace Barratt.Fold

open scoped unitInterval
open Overlap
attribute [local instance] V_t2 V_compact X_t2 X_compact

def point : End X := (pointedMaps X X).pt

def contract : Sweep where
  low := cap
  high := ⟨fun z => cap (max z.2 z.1.1,F.val z.1.2),by fun_prop⟩
  base := cap_base
  side t s := by
    change cap (max s t,F.val SigmaA.pt) = X.pt
    rw [F.property,cap_base]
  floor t x := by
    change cap (max 0 t,F.val x) = _
    rw [max_eq_right (show 0 ≤ t from t.property.1)]
  tip t x := by
    change cap (max 1 t,F.val x) = X.pt
    rw [max_eq_left (show t ≤ 1 from t.property.2),cap_one]

theorem contracted : contract.run 1 = point := by
  apply Sweep.eq
  · intro x
    exact cap_one x
  · intro s x
    change cap (max s 1,F.val x) = X.pt
    rw [max_eq_right (show s ≤ 1 from s.property.2),cap_one]

structure Carries (f : End X) (u : End SigmaA) : Prop where
  low (x : SigmaA.carrier) : f.val (inclusion.f x) = inclusion.f (u.val x)
  high (s : I) (x : SigmaA.carrier) : f.val (cap (s,x)) = cap (s,u.val x)

theorem contract_start : Carries (contract.run 0) F where
  low x := (contract.on_low 0 x).trans (cap_zero x)
  high s x := by
    rw [Sweep.on_high]
    change cap (max s 0,F.val x) = _
    rw [max_eq_left (show 0 ≤ s from s.property.1)]

def delay (f : End X) : Sweep where
  low := ⟨fun z => f.val (inclusion.f z.2),by fun_prop⟩
  high := ⟨fun z => f.val (cap (slide false (z.2,z.1.1),z.1.2)),by fun_prop⟩
  base t := by simp only [ContinuousMap.coe_mk,inclusion.base,f.property]
  side t s := by simp only [ContinuousMap.coe_mk,cap_base,f.property]
  floor t x := by simp only [ContinuousMap.coe_mk,slide_zero,cap_zero]
  tip t x := by simp only [ContinuousMap.coe_mk,slide_one,cap_one,f.property]

theorem delay_start (f : End X) : (delay f).run 0 = f := by
  apply Sweep.eq
  · intro x; rfl
  · intro s x
    change f.val (cap (slide false (s,0),x)) = _
    rw [slide_start]

theorem delay_join (f : End X) : Joined f ((delay f).run 1) := by
  have E := (delay f).joins
  rw [delay_start] at E
  exact E

theorem delayed_low {f : End X} {u : End SigmaA} (h : Carries f u) (x : SigmaA.carrier) :
    ((delay f).run 1).val (inclusion.f x) = inclusion.f (u.val x) :=
  ((delay f).on_low 1 x).trans (h.low x)

theorem delayed_high {f : End X} {u : End SigmaA} (h : Carries f u) (s : I) (x : SigmaA.carrier) :
    ((delay f).run 1).val (cap (s,x)) = cap (slide false (s,1),u.val x) :=
  ((delay f).on_high 1 s x).trans (h.high _ x)

end Barratt.Fold

end

/-! The first half of each cone segment runs through the coherence
square in the bottom copy. The second runs out to the cone point.
At both ends the square is stationary, so only a delay remains. -/
noncomputable section
namespace Barratt.Fold

open scoped unitInterval
open Overlap
attribute [local instance] V_t2 V_compact X_t2 X_compact

namespace Coherent
variable (h : Coherent F G)

def strip : C((I × SigmaA.carrier) × I,X.carrier) :=
  ⟨fun z => inclusion.f ((h.K (z.1.1,unitInterval.symm z.2)).val z.1.2),by fun_prop⟩

def outer : C((I × SigmaA.carrier) × I,X.carrier) :=
  ⟨fun z => cap (z.2,(h.path z.1.1).val z.1.2),by fun_prop⟩

theorem seam (z : I × SigmaA.carrier) : h.strip (z,1) = h.outer (z,0) := by
  change inclusion.f ((h.K (z.1,unitInterval.symm 1)).val z.2) = cap (0,(h.path z.1).val z.2)
  rw [unitInterval.symm_one,h.left,cap_zero]
  rfl

def bridge : Sweep where
  low := ⟨fun z => inclusion.f ((h.path z.1).val z.2),by fun_prop⟩
  high := Collar.join h.strip h.outer h.seam
  base t := by simp only [ContinuousMap.coe_mk,(h.path t).property,inclusion.base]
  side t s := by
    simp only [Collar.join,ContinuousMap.coe_mk,strip,outer]
    split
    · exact (congrArg inclusion.f (h.K _).property).trans inclusion.base
    · rw [(h.path t).property,cap_base]
  floor t x := by
    rw [Collar.join_zero]
    change inclusion.f ((h.K (t,unitInterval.symm 0)).val x) =
      inclusion.f ((h.path t).val (F.val x))
    rw [unitInterval.symm_zero,h.right]
    rfl
  tip t x := by
    rw [Collar.join_one]
    exact cap_one _

theorem edge (t s : I) (x : SigmaA.carrier) (ht : t = 0 ∨ t = 1) :
    h.bridge.high ((t,x),s) = cap (slide false (s,1),(h.path t).val x) := by
  change Collar.join h.strip h.outer h.seam ((t,x),s) = _
  have E : slide false (s,1) = Set.projIcc 0 1 zero_le_one (2*(s:ℝ)-1) := by
    simp only [slide,ContinuousMap.coe_mk,Bool.false_eq_true,if_false,show ((1:I):ℝ) = 1 from rfl]
    congr 1; ring
  rw [E]
  simp only [Collar.join,ContinuousMap.coe_mk]
  split
  · rename_i hs
    have he : Set.projIcc 0 1 zero_le_one (2*(s:ℝ)-1) = (0:I) :=
      Set.projIcc_of_le_left zero_le_one (by linarith)
    rw [he,cap_zero]
    simp only [strip,ContinuousMap.coe_mk,h.fixed _ _ ht]
    rfl
  · rfl

theorem endpoint (t : I) (ht : t = 0 ∨ t = 1) {f : End X} (hf : Carries f (h.path t)) :
    h.bridge.run t = (delay f).run 1 := by
  apply Sweep.eq
  · intro x
    exact (delayed_low hf x).symm
  · intro s x
    exact (h.edge t s x ht).trans (delayed_high hf s x).symm

include h in
theorem null {f : End X} (hf : Carries f G) : Joined f point := by
  have E := h.bridge.joins
  rw [h.endpoint 0 (.inl rfl) (f := contract.run 0) (by rw [h.path.source]; exact contract_start),
      h.endpoint 1 (.inr rfl) (f := f) (by rw [h.path.target]; exact hf)] at E
  have L := contract.joins
  rw [contracted] at L
  exact (delay_join f).trans (E.symm.trans ((delay_join _).symm.trans L))

end Coherent

theorem null {f : End X} (hf : Carries f G) : Joined f point :=
  (Classical.choice coherent).null hf

end Barratt.Fold

end

/-! The double fold in the outer coordinate is the fourth power under
suspension addition. Its action on each part of the cone is G. -/
noncomputable section
namespace Barratt.Fold

open scoped unitInterval
open Slot Function
attribute [local instance] V_t2 V_compact X_t2 X_compact Y_t2 Y_compact

def fourLoop := let p := (idLoop Y).trans (idLoop Y); p.trans p
def outerFour : End X := unpack (A := Y) (B := X) fourLoop

theorem trans_same {T : Type} [TopologicalSpace T] {a : T} (p : Path a a) (t : I) :
    p.trans p t = p (fold t) := by
  rw [Path.trans_apply,fold]
  have hl := t.property.1
  have hr := t.property.2
  split
  · rename_i h
    rw [Set.projIcc_of_mem zero_le_one
      (show 2*(t:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩)]
  · rename_i h
    rw [Set.projIcc_of_mem zero_le_one
      (show 2*(t:ℝ)-1 ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩)]

theorem outer_meridian (t : I) (y : Y.carrier) :
    outerFour.val (Y.meridian (t,y)) = Y.meridian (fold (fold t),y) := by
  change (fourLoop t).val y = _
  unfold fourLoop
  dsimp only
  rw [trans_same,trans_same]
  rfl

theorem outer_wrap (z : Moore2.carrier) (a : Stage) :
    outerFour.val (wrap Moore2 (z,a)) =
      wrap Moore2 (z,update a.1 0 (fold (fold (a.1 0))),a.2) := by
  let f (t : Fin 19 → I) := suspended (Moore2.smash HP2) 18
    (fun i => t i.succ,Moore2.pair HP2 (z,a.2))
  let p := fold (fold (a.1 0))
  change outerFour.val (Y.meridian (a.1 0,f a.1)) =
    Y.meridian (update a.1 0 p 0,f (update a.1 0 p))
  rw [outer_meridian,update_self]
  simp only [f,update_of_ne (Fin.succ_ne_zero _)]
  rfl

theorem carries : Carries outerFour G where
  low x := by
    obtain ⟨⟨z,a⟩,rfl⟩ := (wrap_collapse S1).onto x
    rw [inc_wrap,outer_wrap,G_wrap,inc_wrap]
  high s x := by
    obtain ⟨⟨z,a⟩,rfl⟩ := (wrap_collapse S1).onto x
    rw [cap_wrap,outer_wrap,G_wrap,cap_wrap]

theorem outer_null : Joined outerFour point := null carries

end Barratt.Fold

end
