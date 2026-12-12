import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! General position for a compact space admitting an injection into a
smaller Euclidean space. Uniform approximation and a small translation
give a uniform positive gap from the origin. -/
noncomputable section
namespace Barratt.Height

open Set Function

variable {K E L : Type} [TopologicalSpace K] [Fintype E] [Fintype L]

def smoothPull (a : C(K,E → ℝ)) : Subalgebra ℝ C(K,ℝ) where
  carrier := {u | ∃ f : (E → ℝ) → ℝ, ContDiff ℝ 1 f ∧ ∀ x, f (a x) = u x}
  algebraMap_mem' r := ⟨fun _ => r,contDiff_const,fun _ => rfl⟩
  add_mem' := by
    rintro u v ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    exact ⟨_,hf.add hg,fun x => congrArg₂ (·+·) (ef x) (eg x)⟩
  mul_mem' := by
    rintro u v ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    exact ⟨_,hf.mul hg,fun x => congrArg₂ (·*·) (ef x) (eg x)⟩

theorem smooth_sep (a : C(K,E → ℝ)) (h : Injective a) : (smoothPull a).SeparatesPoints := by
  intro x y he
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (h.ne he)
  let u : C(K,ℝ) := ⟨fun x => a x i,by fun_prop⟩
  have hu : u ∈ smoothPull a := ⟨fun p : E → ℝ => p i,by fun_prop,fun _ => rfl⟩
  exact ⟨u,⟨u,hu,rfl⟩,hi⟩

variable [CompactSpace K]

theorem smooth_near (a : C(K,E → ℝ)) (h : Injective a) (u : K → ℝ) (hu : Continuous u)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : (E → ℝ) → ℝ, ContDiff ℝ 1 f ∧ ∀ x, |f (a x) - u x| < δ := by
  obtain ⟨g,hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (smoothPull a) (smooth_sep a h) u hu δ hδ
  obtain ⟨f,hf,ef⟩ := g.property
  refine ⟨f,hf,fun x => ?_⟩
  rw [ef,← Real.norm_eq_abs]
  exact hg x

def Avoid (K L : Type) [TopologicalSpace K] [Fintype L] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ u : C(K,L → ℝ), ∃ g : C(K,L → ℝ), ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧
    (∀ x i, |g x i - u x i| < ε) ∧ (∀ x, ∃ i, η ≤ |g x i|)

theorem avoid (a : C(K,E → ℝ)) (h : Injective a) (d : Fintype.card E < Fintype.card L) :
    Avoid K L := by
  intro ε hε u
  choose f hf ef using fun i : L => smooth_near a h (fun x => u x i) (by fun_prop) (half_pos hε)
  let F : (E → ℝ) → L → ℝ := fun x i => f i x
  have H : ContDiff ℝ 1 F := contDiff_pi.mpr hf
  have hd := H.dense_compl_range_of_finrank_lt_finrank (by simpa only [Module.finrank_pi] using d)
  obtain ⟨z,hz,hz₀⟩ := hd.exists_dist_lt 0 (half_pos hε)
  rw [dist_zero_left] at hz₀
  let g : C(K,L → ℝ) := ⟨fun x => F (a x) - z,(H.continuous.comp a.continuous).sub continuous_const⟩
  have he : (0 : L → ℝ) ∈ (Set.range g)ᶜ := by
    rintro ⟨x,hx⟩
    exact hz ⟨a x,sub_eq_zero.mp hx⟩
  obtain ⟨r,hr,hrg⟩ := Metric.isOpen_iff.mp (isCompact_range g.continuous).isClosed.isOpen_compl _ he
  refine ⟨g,min r ε,lt_min hr hε,min_le_right _ _,?_,?_⟩
  · intro x i
    change |f i (a x) - z i - u x i| < ε
    have hz' := (norm_le_pi_norm z i).trans_lt hz₀
    rw [Real.norm_eq_abs,abs_lt] at hz'
    have h' := abs_lt.mp (ef i x)
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · intro x
    by_contra! hsmall
    have hnorm : ‖g x‖ < r := (pi_norm_lt_iff hr).mpr fun i => by
      rw [Real.norm_eq_abs]
      exact lt_of_lt_of_le (hsmall i) (min_le_left _ _)
    exact hrg (show g x ∈ Metric.ball 0 r from Metric.mem_ball.mpr
      (by rw [dist_zero_right]; exact hnorm)) ⟨x,rfl⟩

end Barratt.Height
