import Barratt.Height.Avoid
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.UnitInterval

/-! A radial deformation on a disk with the sup norm. It is defined
for a small perturbation of a field supported away from the boundary
provided the perturbed field has no zero. -/
noncomputable section
namespace Barratt.Cellular

open scoped unitInterval
open NormedSpace

abbrev Disk (L : Type) [Fintype L] := ↥(Metric.closedBall (0 : L → ℝ) 1)

namespace Disk
variable {L : Type} [Fintype L] (v : Disk L)

theorem compact (L : Type) [Fintype L] : CompactSpace (Disk L) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

theorem bound : ‖v.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using v.property

theorem coord (i : L) : ‖v.val i‖ ≤ 1 := (norm_le_pi_norm _ _).trans (bound v)

def mid (L : Type) [Fintype L] : Disk L :=
  ⟨0,by simp [Metric.mem_closedBall]⟩

def wrap (x : L → ℝ) (h : ‖x‖ ≤ 1) : Disk L :=
  ⟨x,by simpa [Metric.mem_closedBall] using h⟩

def bump : ℝ := min 1 (2 * (1 - ‖v.val‖))

@[fun_prop] theorem continuous_bump : Continuous (bump (L := L)) := by unfold bump; fun_prop

theorem bump_nonneg : 0 ≤ bump v := le_min zero_le_one (by linarith [bound v])

def field : C(Disk L,L → ℝ) := ⟨fun z => bump z • z.val,by fun_prop⟩

theorem field_edge (h : ‖v.val‖ = 1) : field v = 0 := by simp [field,bump,h]

def kick (a : L → ℝ) := v.val + bump v • (a - field v)

theorem kick_ne {a : L → ℝ} (ha : a ≠ 0) (h : ‖a - field v‖ < 1/8) : kick v a ≠ 0 := by
  by_cases e : ‖v.val‖ ≤ 1/2
  · have m : bump v = 1 := min_eq_left (by linarith)
    change v.val + bump v • (a - bump v • v.val) ≠ 0
    simpa [m,add_comm] using ha
  have b := min_le_left (1:ℝ) (2 * (1 - ‖v.val‖))
  change bump v ≤ 1 at b
  intro bad
  have eq := eq_neg_of_add_eq_zero_left bad
  have hh := congrArg (norm (E := L → ℝ)) eq
  rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (bump_nonneg v)] at hh
  nlinarith [norm_nonneg (a - field v)]

def step (a : L → ℝ) (t : I) := (1-(t:ℝ)) • v.val + (t:ℝ) • normalize (kick v a)

theorem step_bound (a : L → ℝ) (t : I) : ‖step v a t‖ ≤ 1 := by
  unfold step
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg t.property.1,abs_of_nonneg (sub_nonneg.mpr t.property.2)]
  have he : ‖normalize (kick v a)‖ ≤ 1 := by
    by_cases h : kick v a = 0
    · simp [h]
    · exact (norm_normalize h).le
  nlinarith [bound v,t.property.1,t.property.2]

def move (a : L → ℝ) (t : I) : Disk L := wrap (step v a t) (step_bound v a t)

theorem move_edge (a : L → ℝ) (t : I) (h : ‖v.val‖ = 1) : move v a t = v := by
  apply Subtype.ext
  change step v a t = _
  have E : kick v a = v.val := by simp [kick,bump,h]
  rw [step,E,normalize_eq_self_of_norm_eq_one h,← add_smul,sub_add_cancel,one_smul]

theorem move_start (a : L → ℝ) : move v a 0 = v := by
  apply Subtype.ext
  change step v a 0 = _
  simp [step]

theorem move_end (a : L → ℝ) (h : kick v a ≠ 0) : ‖(move v a 1).val‖ = 1 := by
  change ‖step v a 1‖ = 1
  simpa [step] using norm_normalize h

theorem move_cont {T : Type} [TopologicalSpace T] {f : T → Disk L} {a : T → L → ℝ}
    {t : T → I} (hf : Continuous f) (ha : Continuous a) (ht : Continuous t)
    (h : ∀ x, kick (f x) (a x) ≠ 0) : Continuous (fun x => move (f x) (a x) (t x)) := by
  have b : Continuous (fun x => kick (f x) (a x)) := by unfold kick; fun_prop
  have p : Continuous (fun x => normalize (kick (f x) (a x))) :=
    (b.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (h x))).smul b
  apply Continuous.subtype_mk
  change Continuous (fun x => (1-(t x:ℝ)) • (f x).val +
    (t x:ℝ) • normalize (kick (f x) (a x)))
  fun_prop

end Disk

end Barratt.Cellular
