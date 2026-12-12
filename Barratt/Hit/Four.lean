import Barratt.AS.PlaneSquare

/-! No nullhomotopy of the fourth multiple exists. The argument
uses only the actual loop test, fourfold Bockstein, signed shuffles,
the Cartan formula and the intersection of the projective lines. -/
noncomputable section
namespace Barratt.AS

attribute [local instance] circle_compact circle_t2 Moore2_compact Moore2_t2
  HP2_compact HP2_t2 Based.sus_compact Based.sus_t2 Based.smash_compact Based.smash_t2

namespace Oriented

def geometric {R : Type} [Ring R] (l : Oriented R) : Oriented R :=
  ⟨⟨l.j,l.h,upperProduct l.h,l.loop,l.low,upperProduct_strong l.h l.low⟩,
    l.lower,l.hp,upperProduct_integral l.hp,l.moore⟩

theorem squares (l : Oriented F₂) : SquareLetters l.geometric.toLetters where
  lower := ((plane_sq_four l.h).smash_r l.low_squares).susp 18
  upper := ((plane_sq_four l.h).smash_r (l.low_squares.pre bottom).sus).susp 18
  last := (l.low_squares.smash (plane_upper_squares (Red.pre UpperSlot.p
    (upperProduct l.h)))).susp 18

end Oriented
end Barratt.AS

namespace Barratt.Actual
open AS

theorem four_ne_one : x ^ 4 ≠ 1 :=
  Hit.Extension.four_ne_of_squares Oriented.mod2.geometric Oriented.mod2.squares

theorem lower_bound_eight :
    ∃ z : HomotopyGroup.Pi 102 X.carrier X.pt, pinchStar z = 1 ∧ z ^ 4 ≠ 1 :=
  ⟨x,projected,four_ne_one⟩

end Barratt.Actual
