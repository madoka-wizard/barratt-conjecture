import Barratt.DoubleLoop.Slice
import Barratt.FourCell

/-! The double adjoint detects the eighth power on the double loop
space. This rules out the strong version as well. -/
noncomputable section
namespace Barratt.Double

open scoped unitInterval
open CubeMap Sphere LoopFam

/-- Concatenation in the outer loop direction. -/
def powerMap (D : Based) : ℕ → LoopFam (loops D).carrier D
  | 0 => unit _ D
  | n+1 => mul (powerMap D n) (ContinuousMap.id _)

theorem power_at_base (D : Based) (n : ℕ) :
    powerMap D n (loops D).pt = Path.refl D.pt := by
  induction n with
  | zero => rfl
  | succ n ih => exact mul_base ih rfl

theorem power_family {T : Type} [TopologicalSpace T] {D : Based}
    (f : LoopFam T D) (n : ℕ) :
    cls ((powerMap D n).comp f) = cls f ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    change cls (mul ((powerMap D n).comp f) f) = _
    rw [cls_mul,ih,pow_succ]

def rep : Rep I101 (loops X) := adjoint (Actual.construction.sphere Actual.filling)

theorem rep_class : cl rep = adjointHom X Actual.x := rfl

/-- The actual map from the 100-sphere to the double loop space. -/
def a : LoopFam S100.carrier (loops X) := family rep

theorem a_base : a S100.pt = (loops (loops X)).pt := family_base rep

theorem eight_nonzero : cls a ^ 8 ≠ 1 := by
  intro h
  have E := (test rep 3).mp h
  rw [rep_class,← map_pow] at E
  exact Actual.eight_nonzero (adjoint_injective X (E.trans (map_one _).symm))

theorem sixteen : cls a ^ 16 = 1 := by
  apply (test rep 4).mpr
  rw [rep_class,← map_pow,show (2:ℕ)^4 = 16 from rfl,upper_sixteen,map_one]

theorem order : orderOf (cls a) = 16 :=
  orderOf_eq_prime_pow (p := 2) (n := 3) eight_nonzero sixteen

theorem detects :
    ¬ ((powerMap (loops X) 8).comp a).Homotopic (unit _ (loops X)) := by
  intro h
  apply eight_nonzero
  rw [← power_family,cls_of_homotopic h,cls_unit]

/-- Even a free homotopy to the constant family of trivial double loops
would contradict the order of the class. -/
theorem power_not_null :
    ¬ (powerMap (loops X) 8).Homotopic (unit _ (loops X)) := by
  intro h
  exact detects (h.comp (ContinuousMap.Homotopic.refl a))

def Strong : Prop :=
  ∀ (B : Based), ConnectedSpace B.carrier →
    ∀ p r : ℕ, p.Prime → IdentityOrder B.sus (p^r) →
      (powerMap (loops B.sus.sus) (p^(r+1))).Homotopic (unit _ (loops B.sus.sus))

theorem strong_refutation : ¬ Strong := by
  intro h
  letI := Z_pathConnected
  exact power_not_null (h Z inferInstance 2 2 Nat.prime_two identity_exact)

end Barratt.Double
