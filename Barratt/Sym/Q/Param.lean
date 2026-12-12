import Barratt.Sym.Grid.Stage

/-! Invariance under the addition of a tuple of arbitrary cochains. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Q
open Steen.Space
variable {u v w : Op S} {x y : Op (loops S k)}

variable {ι : Type} [Finite ι] (p : ι → ℕ)

theorem params_zero (pr : 0 < r)
    {z : Classes (space (Grid.Params p) k)} (h : z ∈ group (space (Grid.Params p) k) (r+k+1)) :
    z = 0 := by
  let a := Grid.params p k (r+2)
  have E : proj (Grid.Params p) k z = 0 := by
    obtain ⟨x,hx,rfl⟩ := h
    exact a.starts (by omega) (Cof.fst_cycle hx)
  obtain ⟨y,hy,ey⟩ := Cof.exact_at (f := epsilon (Grid.Params p) k) pr h E
  rw [← ey,a.bottom.starts (by omega) hy,map_zero]

theorem params_axis (a : Stages S k d) (pr : 0 < r)
    {z : Classes (space (prod S (Grid.Params p)) k)}
    (h : z ∈ group (space (prod S (Grid.Params p)) k) (r+k+1))
    (l : act k (axis S (Grid.Params p)) z = 0) : z = 0 := by
  let b := Grid.params p k (r+2)
  have m := params_zero p pr (act_mem (other S _) h)
  obtain ⟨y,hy,ey⟩ := bridge_lift a b pr (by omega) h
  have H := mixed_low a.bottom.clean b.bottom.clean b.bottom.finite a.bottom.starts
    b.bottom.starts hy.toCycle (by omega) hy.l hy.r'
  rw [cut_fixed l m,H,map_zero] at ey
  exact ey.symm

theorem param_equal (a : Stages S k d) (pr : 0 < r) (f g : Map (prod S (Grid.Params p)) T)
    (e : (axis _ _).then f = (axis _ _).then g)
    {u : Op (space T k)} (h : Degree (r+k+1) u) (b : Reduced u)
    (q : rest (induced k f) (diff u) = rest (induced k g) (diff u)) :
    act k f (cls u) = act k g (cls u) := by
  have C : Cycle (r+k+1) (rest (induced k f) u + rest (induced k g) u) :=
    ⟨(h.rest _).add (h.rest _),(b.rest _).add (b.rest _),
      by rw [diff_add,← rest_diff,← rest_diff,q,cancel]⟩
  have H := C.mem
  rw [map_add] at H
  rw [← rev_add]
  exact params_axis p a pr H (by
    change act k (axis _ _) (act k f (cls u) + act k g (cls u)) = 0
    rw [map_add,act_comp,act_comp,e,add_self])

end Q

end Barratt.Sym
