import Barratt.Comparison.Square
import Mathlib.Data.Nat.Choose.Basic

/-!
# Binomial coefficients in the Steenrod and lambda calculations

The short recurrence used for kernel evaluation agrees with Pascal's
triangle in Mathlib for every pair of indices, including k > n.
-/

namespace Barratt.Square

theorem binom_eq_choose (n k : Nat) : binom n k = n.choose k := by
  induction k with
  | zero => simp [binom]
  | succ k ih =>
    rw [binom, ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]

theorem oddBinom_iff (n k : Nat) : oddBinom n k = true ↔ n.choose k % 2 = 1 := by
  simp [oddBinom, binom_eq_choose]

end Barratt.Square
