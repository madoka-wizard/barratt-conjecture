import Barratt.Paper.Theorem

/-!
# A counterexample to Barratt's conjecture

The paper uses additive notation. The two examples below check the
multiplicative statement on the smash product and the negation of
the conjecture with its quantifiers expanded.
-/

namespace Barratt

/-- The sharp bound in additive notation, with the particular class
constructed on the smash product. -/
theorem sharp_bound :
    (∀ y : Additive (HomotopyGroup.Pi 102 (Paper.P21.smash HP2).carrier
        (Paper.P21.smash HP2).pt), (16 : ℕ) • y = 0) ∧
    (8 : ℕ) • Additive.ofMul Paper.x ≠ 0 := by
  constructor
  · intro y
    exact congrArg Additive.ofMul (Paper.upper y.toMul)
  · exact fun h => Paper.eight_nonzero (congrArg Additive.toMul h)

example :
    orderOf Paper.identityClass = 4 ∧
    Monoid.exponent (HomotopyGroup.Pi 102 (Paper.P21.smash HP2).carrier
      (Paper.P21.smash HP2).pt) = 16 ∧
    orderOf Paper.x = 16 ∧ Paper.x ^ 8 ≠ 1 :=
  Paper.main

example :
    ¬ (∀ (B : Based), ConnectedSpace B.carrier →
      ∀ p r : ℕ, p.Prime → IdentityOrder B.sus (p ^ r) →
        ∀ (k : ℕ) (x : HomotopyGroup.Pi (k+1) B.sus.sus.carrier B.sus.sus.pt),
          x ^ (p ^ (r+1)) = 1) :=
  refutation

end Barratt
