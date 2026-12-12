import Barratt.Space

/-!
# Compactness and separation of the quaternionic projective plane

The unit sphere for the product norm surjects continuously onto the
quotient. For separation we exhibit a continuous injection into the
space of quaternionic matrices using the normalized outer product.
-/

noncomputable section
namespace Barratt

open scoped Quaternion

private abbrev Col := Fin 3 → ℍ
private abbrev UnitColumns := Metric.sphere (0 : Col) 1

private theorem scalar_ne {r : ℝ} (h : r ≠ 0) : (r : ℍ) ≠ 0 := by
  intro he
  apply h
  exact congrArg (fun x : ℍ => x.re) he

private def unitColumn (x : UnitColumns) : Columns := by
  refine ⟨x.val, ?_⟩
  have h := x.property
  simp only [Metric.mem_sphere, dist_zero_right] at h
  intro hx
  rw [hx, norm_zero] at h
  exact zero_ne_one h

private theorem normalized (x : Columns) : (‖x.val‖⁻¹ : ℝ) • x.val ∈ UnitColumns := by
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.property)]

theorem HP2_compact : CompactSpace HP2.carrier := by
  letI : CompactSpace UnitColumns := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let f : UnitColumns → Quot rightLine := fun x => Quot.mk _ (unitColumn x)
  have hf : Continuous f := by
    have hc : Continuous unitColumn :=
      Continuous.subtype_mk (f := fun x : UnitColumns => x.val) continuous_subtype_val _
    exact continuous_quot_mk.comp hc
  refine Function.Surjective.compactSpace hf ?_
  intro p
  refine Quot.inductionOn p ?_
  intro x
  refine ⟨⟨_,normalized x⟩, Eq.symm (Quot.sound ?_)⟩
  refine ⟨((‖x.val‖⁻¹ : ℝ) : ℍ),
    scalar_ne (inv_ne_zero (norm_ne_zero_iff.mpr x.property)), fun i => ?_⟩
  exact (Quaternion.mul_coe_eq_smul _ _).symm

private theorem pivot (x : Columns) : ∃ i, x.val i ≠ 0 := by
  by_contra! h
  exact x.property (funext h)

private def mass (x : Columns) : ℝ := ∑ i, Quaternion.normSq (x.val i)

private theorem mass_pos (x : Columns) : 0 < mass x := by
  obtain ⟨i,hi⟩ := pivot x
  refine Finset.sum_pos' (fun _ _ => Quaternion.normSq_nonneg)
    ⟨i, Finset.mem_univ _, ?_⟩
  rw [Quaternion.normSq_eq_norm_mul_self]
  exact mul_pos (norm_pos_iff.mpr hi) (norm_pos_iff.mpr hi)

private theorem continuous_column : Continuous (fun x : Columns => x.val) := by
  exact continuous_subtype_val

private theorem continuous_mass : Continuous mass := by
  unfold mass
  simp only [Fin.sum_univ_three]
  have hc (i : Fin 3) : Continuous (fun x : Columns => Quaternion.normSq (x.val i)) :=
    Quaternion.continuous_normSq.comp ((continuous_apply i).comp continuous_column)
  exact ((hc 0).add (hc 1)).add (hc 2)

private def matrix (x : Columns) (i j : Fin 3) : ℍ :=
  (mass x)⁻¹ • (x.val i * star (x.val j))

private theorem continuous_matrix : Continuous matrix := by
  have hc := continuous_mass.inv₀ (fun x => (mass_pos x).ne')
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact hc.smul (((continuous_apply i).comp continuous_column).mul
    ((continuous_apply j).comp continuous_column).star)

private theorem matrix_invariant (x y : Columns) (h : rightLine x y) :
    matrix x = matrix y := by
  obtain ⟨q,hq,h⟩ := h
  have hn : Quaternion.normSq q ≠ 0 := fun he => hq (Quaternion.normSq_eq_zero.mp he)
  have hm : mass y = mass x * Quaternion.normSq q := by
    simp only [mass, h, map_mul, Finset.sum_mul]
  funext i j
  have hprod : y.val i * star (y.val j) =
      Quaternion.normSq q • (x.val i * star (x.val j)) := by
    rw [h i, h j, star_mul, mul_assoc, ← mul_assoc q, Quaternion.self_mul_star,
      Quaternion.coe_mul_eq_smul, Algebra.mul_smul_comm]
  unfold matrix
  rw [hm, hprod, smul_smul, mul_comm (mass x), mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ hn, mul_one]

private def factor (x : Columns) (j : Fin 3) : ℍ :=
  star (x.val j) * (((mass x)⁻¹ : ℝ) : ℍ)

private theorem factorization (x : Columns) (i j : Fin 3) :
    x.val i * factor x j = matrix x i j := by
  rw [factor, ← mul_assoc, Quaternion.mul_coe_eq_smul]
  rfl

private theorem matrix_reflects (x y : Columns) (h : matrix x = matrix y) :
    rightLine x y := by
  obtain ⟨j,hj⟩ := pivot y
  have hy : factor y j ≠ 0 :=
    mul_ne_zero (by simpa using hj) (scalar_ne (inv_ne_zero (mass_pos y).ne'))
  let q := factor x j * (factor y j)⁻¹
  have he : ∀ i, y.val i = x.val i * q := by
    intro i
    unfold q
    rw [← mul_assoc, factorization, h, ← factorization, mul_inv_cancel_right₀ hy]
  refine ⟨q, ?_, he⟩
  intro hq
  exact hj (by rw [he, hq, mul_zero])

theorem HP2_t2 : T2Space HP2.carrier := by
  change T2Space (Quot rightLine)
  apply T2Space.of_injective_continuous _ (continuous_quot_lift matrix_invariant continuous_matrix)
  intro x y
  refine Quot.inductionOn x (fun a => ?_)
  refine Quot.inductionOn y (fun b => ?_)
  intro h
  exact Quot.sound (matrix_reflects a b h)

end Barratt
