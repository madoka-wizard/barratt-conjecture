import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.Group.Commute.Basic

/-!
# The four-letter identities

The convention is [x,y] = x y x⁻¹ y⁻¹. Only commuting pairs with
overlapping inputs are used. The Jacobi formula is obtained by expanding
[x,cd] in two ways, with x = [a,b] and cd = [c,d] dc.
-/

namespace Barratt.Cohen

open scoped commutatorElement
variable {G : Type*} [Group G]

def L (a b c d : G) : G := ⁅⁅⁅a,b⁆,c⁆,d⁆
def M (a b c d : G) : G := ⁅⁅a,b⁆,⁅c,d⁆⁆

theorem antiM (a b c d : G) : M c d a b = (M a b c d)⁻¹ :=
  (commutatorElement_inv _ _).symm

/-- Every relation is the vanishing of a commutator with a repeated
input. These hypotheses are precisely the commutations used below. -/
structure Relations (a b c d : G) : Prop where
  ab_abd : Commute ⁅a,b⁆ ⁅⁅a,b⁆,d⁆
  abd_abdc : Commute ⁅⁅a,b⁆,d⁆ (L a b d c)
  abc_abdc : Commute ⁅⁅a,b⁆,c⁆ (L a b d c)
  abd_abcd : Commute ⁅⁅a,b⁆,d⁆ (L a b c d)
  abd_abc : Commute ⁅⁅a,b⁆,d⁆ ⁅⁅a,b⁆,c⁆
  cd_abcd : Commute ⁅c,d⁆ (L a b c d)
  cd_abc : Commute ⁅c,d⁆ ⁅⁅a,b⁆,c⁆
  cd_abd : Commute ⁅c,d⁆ ⁅⁅a,b⁆,d⁆
  abcd_abdc : Commute (L a b c d) (L a b d c)

private theorem inverse_input (x y : G) (h : Commute x ⁅x,y⁆) :
    ⁅x⁻¹,y⁆ = ⁅x,y⁆⁻¹ := by
  rw [commutatorElement_inv_left, ← commutatorElement_inv x y]
  exact h.inv_right.inv_mul_cancel

private theorem expand (x y z : G) :
    ⁅x,y*z⁆ = ⁅x,y⁆ * ⁅⁅x,z⁆,y⁆⁻¹ * ⁅x,z⁆ := by
  simp [commutatorElement_def, mul_assoc]

private theorem regroup (x c d : G) (h : Commute ⁅c,d⁆ ⁅x,d*c⁆) :
    ⁅x,c*d⁆ = ⁅x,⁅c,d⁆⁆ * ⁅x,d*c⁆ := by
  have he : c*d = ⁅c,d⁆ * (d*c) := by simp [commutatorElement_def, mul_assoc]
  calc
    ⁅x,c*d⁆ = ⁅x,⁅c,d⁆ * (d*c)⁆ := congrArg (fun y => ⁅x,y⁆) he
    _ = _ := by
      rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc, mul_assoc,
          ← mul_assoc ⁅c,d⁆, h.mul_inv_cancel]

variable {a b c d : G}

theorem Relations.antiL (h : Relations a b c d) : L b a d c = (L a b d c)⁻¹ := by
  unfold L
  rw [← commutatorElement_inv a b, inverse_input _ _ h.ab_abd,
      inverse_input _ _ h.abd_abdc]

theorem Relations.jacobi (h : Relations a b c d) :
    M a b c d = L a b c d * (L a b d c)⁻¹ := by
  let x := ⁅a,b⁆
  let t := ⁅x,c⁆ * ⁅x,d⁆
  have forward : ⁅x,c*d⁆ = (L a b d c)⁻¹ * t := by
    rw [expand]
    change ⁅x,c⁆ * (L a b d c)⁻¹ * ⁅x,d⁆ = _
    rw [h.abc_abdc.inv_right.eq, mul_assoc]
  have reverse : ⁅x,d*c⁆ = (L a b c d)⁻¹ * t := by
    rw [expand]
    change ⁅x,d⁆ * (L a b c d)⁻¹ * ⁅x,c⁆ = _
    rw [h.abd_abcd.inv_right.eq, mul_assoc, h.abd_abc.eq]
  have comm : Commute ⁅c,d⁆ ⁅x,d*c⁆ := by
    rw [reverse]
    exact h.cd_abcd.inv_right.mul_right (h.cd_abc.mul_right h.cd_abd)
  have E := regroup x c d comm
  rw [forward, reverse, ← mul_assoc ⁅x,⁅c,d⁆⁆] at E
  have E' : (L a b d c)⁻¹ = M a b c d * (L a b c d)⁻¹ := mul_right_cancel E
  exact (mul_inv_eq_iff_eq_mul.mp E'.symm).trans h.abcd_abdc.inv_right.eq.symm

end Barratt.Cohen
