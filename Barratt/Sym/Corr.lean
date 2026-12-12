import Barratt.Sym.Q.Tensor

/-! The additivity defect of the corrected square on arbitrary cochains
depends, modulo boundaries, only on the two differentials. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Theta
open Steen.Space
variable {u v w : Op S}

theorem corr_red (b : Reduced u) (n i : ℕ) : Reduced (corr n i u) :=
  (b.square _ _).add (b.mult _ _)

theorem corr_rest (f : Map T S) (n i : ℕ) (u : Op S) :
    rest f (corr n i u) = corr n i (rest f u) := by
  simp only [corr,rest_square,rest_add,rest_mult,rest_diff]

theorem corr_zero (S : Obj) (n i : ℕ) : corr n i (0 : Op S) = 0 := by
  rw [corr,Adem.square_zero,zero_mult,zero_add]

theorem corr_defect (e : i ≤ n) (u v : Op S) :
    cls (corr n i (u+v)) = cls (corr n i u) + cls (corr n i v) +
      cls (mult (n-i+2) (diff v) (diff u)) := by
  rw [← map_add,← map_add]
  apply eq_cls.mpr
  refine ⟨mult (n-i+1) u v + mult (n-i+2) v (diff u),?_⟩
  rw [diff_add,diff_mult_succ,diff_mult_succ (n-i+1),diff_diff,mult_zero,add_zero]
  simp only [corr,square_eq e,diff_add,mult_add,mult_right_add]
  funext k z
  simp only [Pi.add_apply]; grind

theorem corr_change (h : Degree n u) (b : Reduced u) (g : Degree n v) (c : Reduced v)
    (e : diff u = diff v) (p : 0 < i) (l : i ≤ n) :
    cls (corr n i u) + cls (corr n i v) = op S n i (cls (u+v)) := by
  have E : Cycle n (u+v) := ⟨h.add g,b.add c,by rw [diff_add,e,cancel]⟩
  have z : cls (mult (n-i+2) (diff v) (diff v)) = 0 := by
    have q := corr_diff g (by omega : i-1 ≤ n)
    rw [square_eq (by omega : i-1 ≤ n+1),show n+1-(i-1)=n-i+2 by omega] at q
    exact zero_cls.mpr ⟨_,q⟩
  have t := corr_defect l u v
  rw [e,z,add_zero] at t
  rw [← t,op_cycle E,corr,E.closed,mult_zero,add_zero]

theorem d_corr_defect (l : i ≤ n) (u v : Op S) :
    diff (mult (n-i+2) u v) =
      square (n+1) i (u+v) + square (n+1) i u + square (n+1) i v +
      mult (n-i+2) (diff u) v + mult (n-i+2) u (diff v) := by
  have l' : i ≤ n+1 := by omega
  rw [diff_mult_succ (n-i+1),square_eq l',square_eq l',square_eq l',
    show n+1-i=n-i+1 by omega,mult_add,mult_right_add,mult_right_add]
  funext k z; simp only [Pi.add_apply]; grind

end Theta

end Barratt.Sym
