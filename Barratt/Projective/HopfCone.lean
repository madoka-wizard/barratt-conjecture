import Barratt.Projective.HPCompact
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# The quaternionic Hopf map and its based filling in the projective plane

Use the compactified affine line and the boundary of the product unit ball.
The map on this boundary is the quaternionic ratio, extended by infinity
on the second-coordinate zero set. We fill its composite with the inclusion
of the line by a homotopy fixed at the base point.
-/

noncomputable section
namespace Barratt.HopfCone

open Filter Topology
open scoped Quaternion OnePoint unitInterval

abbrev S4 := OnePoint ℍ
abbrev S7 := ↥(Metric.sphere (0 : ℍ × ℍ) 1)

def base7 : S7 := ⟨(1,0), by simp [Prod.norm_def]⟩

private theorem pair_nonzero (z : S7) (h : z.val.1 = 0) (k : z.val.2 = 0) : False := by
  have he : z.val = 0 := Prod.ext h k
  have hs := z.property
  simp [he] at hs

private def col (a b c : ℍ) (h : a = 0 → b = 0 → c = 0 → False) : Columns :=
  ⟨fun i => if i = 0 then a else if i = 1 then b else c, fun he =>
    h (congrFun he 0) (congrFun he 1) (congrFun he 2)⟩

private def point (a b c : ℍ) (h : a = 0 → b = 0 → c = 0 → False) : HP2.carrier :=
  Quot.mk rightLine (col a b c h)

private theorem point_base (h) : point 1 0 0 h = HP2.pt := by
  apply congrArg (Quot.mk rightLine)
  apply Subtype.ext
  funext i
  simp [col]

private def project {Y : Type} [TopologicalSpace Y] (a b c : Y → ℍ)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (h : ∀ y, a y = 0 → b y = 0 → c y = 0 → False) : C(Y, HP2.carrier) := by
  refine ⟨fun y => point (a y) (b y) (c y) (h y), ?_⟩
  have hh : Continuous (fun y => col (a y) (b y) (c y) (h y)) := by
    unfold col
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    by_cases h₀ : i = 0
    · simpa only [if_pos h₀] using ha
    by_cases h₁ : i = 1
    · simpa only [if_neg h₀, if_pos h₁] using hb
    · simpa only [if_neg h₀, if_neg h₁] using hc
  exact continuous_quot_mk.comp hh

private theorem point_scale (a b c a' b' c' q : ℍ) (h h') (hq : q ≠ 0)
    (ha : a' = a * q) (hb : b' = b * q) (hc : c' = c * q) :
    point a b c h = point a' b' c' h' := by
  apply Quot.sound
  refine ⟨q,hq,fun i => ?_⟩
  unfold col
  by_cases h₀ : i = 0
  · simpa only [if_pos h₀] using ha
  by_cases h₁ : i = 1
  · simpa only [if_neg h₀,if_pos h₁] using hb
  · simpa only [if_neg h₀,if_neg h₁] using hc

private def finiteChart : C(ℍ, HP2.carrier) :=
  project id (fun _ => 1) (fun _ => 0) continuous_id continuous_const continuous_const
    (fun _ _ h _ => one_ne_zero h)

private def otherChart : C(ℍ, HP2.carrier) :=
  project (fun _ => 1) id (fun _ => 0) continuous_const continuous_id continuous_const
    (fun _ h _ _ => one_ne_zero h)

private theorem changeChart (z : ℍ) (hz : z ≠ 0) : finiteChart z = otherChart z⁻¹ := by
  exact point_scale z 1 0 1 z⁻¹ 0 z⁻¹ _ _ (inv_ne_zero hz) (mul_inv_cancel₀ hz).symm
    (one_mul _).symm (zero_mul _).symm

private theorem limit_chart : Tendsto finiteChart (coclosedCompact ℍ) (𝓝 HP2.pt) := by
  rw [coclosedCompact_eq_cocompact]
  have hi : Tendsto Inv.inv (cocompact ℍ) (𝓝 (0 : ℍ)) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have hb : otherChart 0 = HP2.pt := point_base _
  rw [← hb]
  apply ((otherChart.continuous.tendsto 0).comp hi).congr'
  have he : ∀ᶠ z : ℍ in cocompact ℍ, z ≠ 0 := isCompact_singleton.compl_mem_cocompact
  exact he.mono (fun z hz => (changeChart z hz).symm)

/-- Inclusion of the quaternionic projective line in the plane. -/
def lower : C(S4, HP2.carrier) := OnePoint.continuousMapMk finiteChart HP2.pt limit_chart

theorem lower_base : lower ∞ = HP2.pt := rfl

open Classical in
def ratio (a b : ℍ) : S4 := if b = 0 then ∞ else ↑(a * b⁻¹)

private theorem ratio_scale (a b q : ℍ) (hq : q ≠ 0) :
    ratio (a * q) (b * q) = ratio a b := by
  by_cases hb : b = 0
  · simp [ratio, hb]
  simp only [ratio, if_neg hb, if_neg (mul_ne_zero hb hq), mul_inv_rev,
    ← mul_assoc, mul_inv_cancel_right₀ hq]

private def readRatio : HP2.carrier → S4 :=
  Quot.lift (fun x : Columns => ratio (x.val 0) (x.val 1)) (by
    rintro x y ⟨q,hq,he⟩
    rw [he, he, ratio_scale _ _ _ hq])

theorem lower_injective : Function.Injective lower := by
  have left : Function.LeftInverse readRatio lower := by
    intro x
    induction x using OnePoint.rec with
    | infty => change ratio 1 0 = ∞; simp [ratio]
    | coe x => change ratio x 1 = ↑x; simp [ratio]
  exact left.injective

theorem lower_embedding : IsEmbedding lower := by
  letI : T2Space HP2.carrier := HP2_t2
  exact (lower.continuous.isClosedEmbedding lower_injective).isEmbedding

private theorem lower_ratio (a b : ℍ) (h : a = 0 → b = 0 → False) :
    lower (ratio a b) = point a b 0 (fun ha hb _ => h ha hb) := by
  unfold ratio
  split
  · rename_i hb
    subst b
    rw [lower_base, ← point_base (fun he _ _ => one_ne_zero he)]
    exact point_scale 1 0 0 a 0 0 a _ _ (fun ha => h ha rfl)
      (one_mul _).symm (zero_mul _).symm (zero_mul _).symm
  · rename_i hb
    exact point_scale (a * b⁻¹) 1 0 a b 0 b _ _ hb (inv_mul_cancel_right₀ hb a).symm
      (one_mul _).symm (zero_mul _).symm

/-- Continuity of the projective ratio follows by embedding the target
line in the plane and using the continuous column (a,b,0). -/
def hopf : C(S7,S4) := by
  let a := fun z : S7 => z.val.1
  let b := fun z : S7 => z.val.2
  let g := project a b (fun _ => 0) (by unfold a; fun_prop) (by unfold b; fun_prop)
    continuous_const (fun z ha hb _ => pair_nonzero z ha hb)
  refine ⟨fun z => ratio (a z) (b z), lower_embedding.isInducing.continuous_iff.mpr ?_⟩
  have he : lower ∘ (fun z => ratio (a z) (b z)) = g :=
    funext fun z => lower_ratio _ _ (pair_nonzero z)
  rw [he]
  exact g.continuous

theorem hopf_apply (z : S7) : hopf z = ratio z.val.1 z.val.2 := rfl

theorem hopf_base : hopf base7 = ∞ := by
  change ratio 1 0 = ∞
  simp [ratio]

private def a (p : I × S7) : ℍ := (1 - (p.1 : ℝ)) • p.2.val.1 + ((p.1 : ℝ) : ℍ)
private def b (p : I × S7) : ℍ := (1 - (p.1 : ℝ)) • p.2.val.2
private def c (p : I × S7) : ℍ :=
  (((p.1 : ℝ) * (1 - (p.1 : ℝ)) * dist p.2 base7 : ℝ) : ℍ)

private theorem a_base (t : I) : a (t,base7) = 1 := by
  change (1 - (t : ℝ)) • (1 : ℍ) + ((t : ℝ) : ℍ) = 1
  rw [← Quaternion.coe_mul_eq_smul, mul_one, ← Quaternion.coe_add, sub_add_cancel,
    Quaternion.coe_one]

private theorem valid (p : I × S7) : a p = 0 → b p = 0 → c p = 0 → False := by
  obtain ⟨t,z⟩ := p
  intro ha hb hc
  have he : (t : ℝ) * (1 - (t : ℝ)) * dist z base7 = 0 :=
    congrArg (fun q : ℍ => q.re) hc
  rcases mul_eq_zero.mp he with ht | hz
  · rcases mul_eq_zero.mp ht with h₀ | h₁
    · exact pair_nonzero z (by simpa [a,h₀] using ha) (by simpa [b,h₀] using hb)
    · have h₁' : (t : ℝ) = 1 := (sub_eq_zero.mp h₁).symm
      simp [a,h₁'] at ha
  · rw [dist_eq_zero.mp hz, a_base] at ha
    exact one_ne_zero ha

/-- Based nullhomotopy in the projective plane. The third coordinate
is positive for an interior parameter away from the base point. -/
def cone : C(I × S7, HP2.carrier) :=
  project a b c (by
    unfold a
    exact Continuous.add (by fun_prop) (Quaternion.continuous_coe.comp (by fun_prop)))
    (by unfold b; fun_prop)
    (by unfold c; exact Quaternion.continuous_coe.comp (by fun_prop)) valid

private theorem cone_eq (p : I × S7) : cone p = point (a p) (b p) (c p) (valid p) := rfl

theorem cone_zero (z : S7) : cone (0,z) = lower (hopf z) := by
  rw [hopf_apply, lower_ratio _ _ (pair_nonzero z), cone_eq]
  apply point_scale _ _ _ _ _ _ 1 _ _ one_ne_zero <;> simp [a,b,c]

theorem cone_one (z : S7) : cone (1,z) = HP2.pt := by
  rw [cone_eq, ← point_base (fun he _ _ => one_ne_zero he)]
  apply point_scale _ _ _ _ _ _ 1 _ _ one_ne_zero <;> simp [a,b,c]

theorem cone_base (t : I) : cone (t,base7) = HP2.pt := by
  rw [cone_eq, ← point_base (fun he _ _ => one_ne_zero he)]
  apply point_scale _ _ _ _ _ _ 1 _ _ one_ne_zero
  · simp [a_base]
  · simp [b, base7]
  · simp [c]

end Barratt.HopfCone
