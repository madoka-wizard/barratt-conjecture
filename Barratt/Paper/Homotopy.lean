import Barratt.Paper.Homeo
import Barratt.FourCell

/-! The order-sixteen class on the smash product in the original statement. -/
noncomputable section
namespace Barratt.Paper

open CubeMap
abbrev Group102 := HomotopyGroup.Pi 102 space.carrier space.pt

theorem based_inverse {D E : Based} (u : D.Map E) (v : E.Map D)
    (h : ∀ a, v.f (u.f a) = a) (z : HomotopyGroup.Pi 102 D.carrier D.pt) :
    induced (Fin 102) v (induced (Fin 102) u z) = z := by
  refine Quotient.inductionOn z fun g => ?_
  change cl (post v (post u g)) = cl g
  exact congrArg cl (GenLoop.ext _ _ fun t => h _)

def iso : Pi102 ≃* Group102 :=
  { induced (Fin 102) toSmash with
    toFun := induced (Fin 102) toSmash
    invFun := induced (Fin 102) fromSmash
    left_inv := based_inverse toSmash fromSmash from_to
    right_inv := based_inverse fromSmash toSmash to_from }

def x : Group102 := iso Actual.x

theorem eight_nonzero : x ^ 8 ≠ 1 := by
  rw [x,← map_pow]
  exact fun h => Actual.eight_nonzero (iso.injective (h.trans iso.map_one.symm))

theorem exists_eight_ne_zero :
    ∃ z : Additive (HomotopyGroup.Pi 102 (P21.smash HP2).carrier (P21.smash HP2).pt),
      (8 : ℕ) • z ≠ 0 :=
  ⟨Additive.ofMul x,fun e => eight_nonzero (congrArg Additive.toMul e)⟩

theorem upper (z : Group102) : z ^ 16 = 1 := by
  apply iso.symm.injective
  rw [map_pow,map_one]
  exact upper_sixteen _

theorem order : orderOf x = 16 :=
  orderOf_eq_prime_pow (p := 2) (n := 3) eight_nonzero (upper x)

theorem exponent :
    Monoid.exponent (HomotopyGroup.Pi 102 (P21.smash HP2).carrier (P21.smash HP2).pt) = 16 := by
  apply Nat.dvd_antisymm
  · exact Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr upper
  · exact order ▸ Monoid.order_dvd_exponent x

end Barratt.Paper
