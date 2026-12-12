import Barratt.Eight
import Barratt.Height.Upper
import Barratt.Fold.Four
import Barratt.Conjecture

/-!
The four-cell counterexample. These statements have no geometric or
computational hypotheses. The sphere and its lower bound are constructed
independently of the power theorem and of the order of the identity.
-/

namespace Barratt

theorem upper_sixteen (x : HomotopyGroup.Pi 102 X.carrier X.pt) : x ^ 16 = 1 :=
  Height.upper Fold.four x

theorem Actual.order : orderOf Actual.x = 16 :=
  Height.exact_order Fold.four Actual.x Actual.eight_nonzero

theorem exponent_sixteen :
    Monoid.exponent (HomotopyGroup.Pi 102 X.carrier X.pt) = 16 :=
  Height.exact_exponent Fold.four witness

theorem identity_twice_nonzero : idClass Y ^ 2 ≠ 1 :=
  fun h => Actual.eight_nonzero (Height.half h Actual.x)

theorem identity_order : orderOf (idClass Y) = 4 :=
  orderOf_eq_prime_pow (p := 2) (n := 1) identity_twice_nonzero Fold.four

theorem identity_exact : IdentityOrder Y 4 := by
  letI := Y_locallyCompact
  exact (identityOrder_iff Y (by decide : 0 < 4)).mpr identity_order

theorem counterexample :
    IdentityOrder Y 4 ∧
      ∃ x : Additive (HomotopyGroup.Pi 102 X.carrier X.pt), (8 : ℕ) • x ≠ 0 :=
  ⟨identity_exact,exists_eight_ne_zero⟩

theorem refutation : ¬ Conjecture := refutation_of_witness identity_exact witness

/-- The two equalities in the main theorem and the negation of the conjecture. -/
theorem four_cell :
    orderOf (idClass Y) = 4 ∧
    Monoid.exponent (HomotopyGroup.Pi 102 X.carrier X.pt) = 16 ∧
    ¬ Conjecture :=
  ⟨identity_order,exponent_sixteen,refutation⟩

end Barratt
