import Barratt.Steenrod.Certificates.Data

/-! Small proof blocks let the kernel discard the arithmetic traces
between blocks. -/

namespace Barratt.Steen

theorem each {p : Nat → Bool} {n : Nat} :
    every n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h,g⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with q|rfl
      · exact g i q
      · exact h
    · intro h
      exact ⟨h n (by omega),fun i hi => h i (by omega)⟩

theorem join {p : Nat → Bool} {m n k : Nat} (h : every m p = true)
    (g : every n (fun i => p (m+i)) = true) (le : k ≤ m+n) : every k p = true := by
  apply each.mpr
  intro i hi
  by_cases e : i < m
  · exact each.mp h i e
  have t := each.mp g (i-m) (by omega)
  simpa only [show m+(i-m) = i by omega] using t

theorem more {p : Nat → Bool} {n : Nat} (h : every n p = true)
    (g : p n = true) : every (n+1) p = true := by rw [every,h,g]; rfl

theorem all_le {p : Nat → Bool} {n : Nat} (h : every (n+1) p = true) :
    ∀ i ≤ n, p i = true := fun i hi => each.mp h i (by omega)

end Barratt.Steen
