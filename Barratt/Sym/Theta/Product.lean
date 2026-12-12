import Barratt.Sym.Theta.Comparison

/-! Elimination of the quadratic term, in a form ready to apply
to the cofiber of a map from the suspended test object. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y : Type} {n m i j k d r p q : ℕ}
namespace Theta
open Steen.Space
variable {u v w : Op S}

open Q

namespace StageOne

theorem prod_off (c : Table.Clean S) (h : Cycle p u) (g : Cycle q v)
    (e : cls u = 0) : cls (mult 0 u v) = 0 := by
  rw [h.change_left c (Cycle.zero S p) g (by rw [e,map_zero]),zero_mult,map_zero]

theorem correction_eq (c : Table.Clean S) (h : Cycle 48 u)
    (e : cls (square 48 1 u) = 0) (g : cls (square 48 2 u) = 0) :
    cls (correction u) = cls (mult 0 u (square 48 8 u)) := by
  simp only [correction,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,
    Nat.reduceSub,h.identity_sq,map_add]
  rw [prod_off c (h.square 1) (h.square 7) e,prod_off c (h.square 2) (h.square 6) g,
    prod_off c (h.square 3) (h.square 5) (three_off h g),add_zero,add_zero,add_zero]

variable (c : Stages T 32 48) (f : Map T attach.total) (e : Gap (within f 32))
  (D : Classes (space T 32) →ₗ[F₂] Classes U)

include c e in

theorem product_zero
    (H : D (act 32 f (beta 32 48 9 upper)) = 0)
    (L : ∀ t, t ∈ group (space attach.total 32) 133 →
      D (act 32 f (op (space attach.total 32) 133 4 t)) = 0)
    (M : D (act 32 f (op (space attach.total 32) 129 8 (beta 32 48 1 upper))) = 0)
    (N : D (act 32 f (cls data.theta)) = 0) :
    D (act 32 f (Q.down attach.total 32 104 (cls (mult 0 bottom (square 48 8 bottom))))) = 0 := by
  have B := compare c f e D H L
  have J := excess c f e D H 49 7 (by decide) (by decide) (by decide) (by decide)
    _ (upper_cycle.square 1)
  have K' := excess c f e D H 50 5 (by decide) (by decide) (by decide) (by decide)
    _ (upper_cycle.square 2)
  rw [sq8_beta1 upper_cycle] at M
  simp only [map_add,J,K',B,N,zero_add] at M
  have P : Cycle 104 (mult 0 bottom (square 48 8 bottom)) := bottom_cycle.prod (bottom_cycle.square 8)
  have C := correction_cycle bottom_cycle
  change D (act 32 f (Q.down attach.total 32 104 (cls (correction bottom)))) = 0 at M
  rw [act_down f (by decide : 0 < 104) C.mem,res_cls,rest_correction] at M
  rw [act_down f (by decide : 0 < 104) P.mem,res_cls,rest_mult,rest_square]
  have E := e (by unfold Hole; decide : Hole 49) (bottom_cycle.square 1)
  have F := e (by unfold Hole; decide : Hole 50) (bottom_cycle.square 2)
  rw [rest_square] at E F
  rwa [correction_eq c.bottom.clean (bottom_cycle.rest _) E F] at M

end StageOne

end Theta

end Barratt.Sym
