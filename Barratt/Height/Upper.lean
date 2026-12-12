import Barratt.Height.Five
import Barratt.Height.Reach
import Barratt.Height.Sphere
import Mathlib.GroupTheory.Exponent

/-! The 102nd homotopy group has exponent dividing sixteen if the
suspension identity is killed by four, and dividing eight if killed
by two. No James equivalence or power theorem is assumed. -/
noncomputable section
namespace Barratt.Height

open LoopFam
attribute [local instance] AS.sphere_compact AS.cube_t2

theorem upper_pow {r k : ℕ} (H : Bounds r (2^k)) (hr : idClass Y ^ r = 1)
    (x : Pi102) : x ^ (2^k) = 1 := by
  apply from_families k _ x
  intro f
  haveI : CompactSpace Z.sus.carrier := Y_compact
  haveI : T2Space Z.sus.carrier := Y_t2
  obtain ⟨w,hw⟩ := onto_suspension Z Collar.mixed f
  exact (congrArg (fun z => z ^ (2^k)) hw).trans (map_power hr H w)

theorem upper (h : idClass Y ^ 4 = 1) (x : Pi102) : x ^ 16 = 1 :=
  upper_pow (k := 4) four h x

theorem half (h : idClass Y ^ 2 = 1) (x : Pi102) : x ^ 8 = 1 :=
  upper_pow (k := 3) two h x

theorem exact_order (h : idClass Y ^ 4 = 1) (x : Pi102) (hx : x ^ 8 ≠ 1) :
    orderOf x = 16 :=
  orderOf_eq_prime_pow (p := 2) (n := 3) hx (upper h x)

theorem exact_exponent (h : idClass Y ^ 4 = 1) (w : WitnessGoal) :
    Monoid.exponent Pi102 = 16 := by
  obtain ⟨x,hx⟩ := w
  apply Nat.dvd_antisymm
  · exact Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr (upper h)
  · exact (exact_order h x hx) ▸ Monoid.order_dvd_exponent x

end Barratt.Height
