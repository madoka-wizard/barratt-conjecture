import Barratt.Comparison.Fundamental
import Barratt.Loops.Equiv
import Barratt.Conjecture
import Mathlib.GroupTheory.Exponent

/-! Conditional reductions via the stable diagrams in the paper.
The theorems in Barratt.FourCell and Barratt.Paper.Theorem need none
of the geometric inputs to the reductions below. -/

namespace Barratt

theorem sixteen_bound (j : JamesIso) (b : Reduced.UpperData) (x : Pi102) :
    x ^ 16 = 1 := by
  letI := Y_locallyCompact
  apply adjoint_injective X
  apply j.atY.injective
  rw [map_pow, map_pow, map_one, map_one]
  exact Reduced.upper b _

theorem order_sixteen (j : JamesIso) (b : Reduced.UpperData) (x : Pi102)
    (hx : x ^ 8 ≠ 1) : orderOf x = 16 :=
  orderOf_eq_prime_pow (p := 2) (n := 3) hx (sixteen_bound j b x)

theorem exponent_of_witness (j : JamesIso) (b : Reduced.UpperData) (hx : WitnessGoal) :
    Monoid.exponent Pi102 = 16 := by
  obtain ⟨x, hn⟩ := hx
  apply Nat.dvd_antisymm
  · exact Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr (sixteen_bound j b)
  · exact (order_sixteen j b x hn) ▸ Monoid.order_dvd_exponent x

theorem identity_from_moore (a : IdentityInput) : IdentityOrder Y 4 := by
  letI := Y_locallyCompact
  exact (identityOrder_iff Y (by decide : 0 < 4)).mpr (identity_order_of_geometry a)

/-- The upper exponent bound is unnecessary for refuting the conjecture. -/
theorem refutation_of_geometry (s : Stable) (w : Words) (u : Comparison s w)
    (j : JamesIso) (c : Sphere.Construction) (h : c.FiberLift) (m : MixedHomology j w.bottom c)
    (a : IdentityInput) : ¬ Conjecture :=
  refutation_of_witness (identity_from_moore a) (exists_witness_of_geometry s w u j c h m)

/-- The stronger statement of the paper, conditional on the independent
input about the fourth stage as well. -/
theorem four_cell_of_geometry (s : Stable) (w : Words) (u : Comparison s w)
    (j : JamesIso) (c : Sphere.Construction) (h : c.FiberLift) (m : MixedHomology j w.bottom c)
    (b : Reduced.UpperData) (a : IdentityInput) :
    IdentityOrder Y 4 ∧ Monoid.exponent Pi102 = 16 ∧ ¬ Conjecture := by
  have hx : WitnessGoal := exists_witness_of_geometry s w u j c h m
  have hi := identity_from_moore a
  exact ⟨hi, exponent_of_witness j b hx, refutation_of_witness hi hx⟩

/-- The order of the identity is used only after the lower bound. -/
theorem refutation_of_normalization (s : Stable) (w : Words)
    (u : Comparison s w) (j : JamesIso) (h : Relative.Coordinates Actual.assembly j w.bottom)
    (n : CellMap.Normalization h.source) (a : IdentityInput) : ¬ Conjecture := by
  have hx := exists_witness_of_normalization s w u j h n
  exact refutation_of_witness (identity_from_moore a) hx

end Barratt
