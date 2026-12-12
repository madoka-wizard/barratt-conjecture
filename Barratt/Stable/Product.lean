import Barratt.Stable.Compare
import Barratt.AS.Sq.Row

/-! Product obstruction, now on the original Alexander–Spanier
cohomology, with the hypotheses isolated in Test. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


open Filter Set Topology
variable {D : Based}

namespace Zone
variable {a b c : Zone D}

open Steen.Space
open Theta Theta.StageOne
variable {P : Tower D} {x : W D}

def composite (c : Choice P x) (R : Root P.last.f) :=
  rest R.low (rest (within c.map 32) StageOne.bottom)

theorem composite_cycle (c : Choice P x) (R : Root P.last.f) : Cycle 48 (composite c R) :=
  (bottom_cycle.rest _).rest _

theorem composite_read (c : Choice P x) (R : Root P.last.f) :
    P.last.a.read (cls (composite c R)) = x := by
  rw [composite,StageOne.bottom,← slope_rest,R.pull,
    ← compute_cls P.last.f (n := 48) (upper_cycle.rest c.map),c.high]

theorem composite_product (c : Choice P x) (R : Root P.last.f) (v : Test D) :
    P.last.a.read (cls (mult 0 (composite c R) (square 48 8 (composite c R)))) = 0 := by
  have E := c.product R v
  have H : Cycle 104 (mult 0 StageOne.bottom (square 48 8 StageOne.bottom)) :=
    bottom_cycle.prod (bottom_cycle.square 8)
  rw [Choice.lastCone,← compose_res] at E
  change Gone P.last.f (res R.cone (Q.act 32 c.map (Q.down _ 32 104 _))) at E
  rw [Q.act_down _ (by decide) H.mem,R.down (by decide) (res_group _ H.mem),res_cls,
    res_cls,rest_mult,rest_square,rest_mult,rest_square] at E
  have g : Cycle 104 (mult 0 (composite c R) (square 48 8 (composite c R))) :=
    (composite_cycle c R).prod ((composite_cycle c R).square 8)
  obtain ⟨z,hz,ez⟩ := read_delta P.last.f (by decide) g E
  exact ez.trans (P.vanish _ hz)

theorem read_equal {z w : Classes a.obj} (h : a.read z = a.read w) :
    ∃ b : Zone D, ∃ e : b ≤ a, res (inc e) z = res (inc e) w := by
  obtain ⟨b,e,g⟩ := read_zero (a := a) (z := z+w) (by rw [map_add,h,Steen.dup])
  rw [map_add,rev_add] at g
  exact ⟨b,e,g⟩

theorem product_compatible {w : Op a.obj} (h : Cycle 48 w) (u : Red D F₂ 48)
    (e : a.read (cls w) = val u.co) :
    a.read (cls (mult 0 w (square 48 8 w))) = val (cup u.co (u.square 8).co) := by
  obtain ⟨b,i,g⟩ := red_cycle a u
  obtain ⟨t,j,q⟩ := read_equal (z := res (inc i) (cls w)) (w := cls (b.loc u.co))
    (by rw [read_inc,read_loc,e])
  have r := h.rest (inc (j.trans i))
  have s : Cycle 48 (t.loc u.co) := g.rest (inc j)
  have f : cls (rest (inc (j.trans i)) w) = cls (t.loc u.co) := q
  have l := congrArg (op t.obj 48 8) f
  rw [op_cycle r,op_cycle s] at l
  rw [← read_inc (j.trans i),res_cls,rest_mult,rest_square,
    Cycle.change_prod t.clean r s (r.square 8) (s.square 8) f l,
    ← loc_square,← loc_cup,read_loc]
  rfl

theorem Test.product (v : Test D) (u : Red D F₂ 48) (h : TrivialBelow u 4) :
    Exact (cup u.co (u.square 8).co) := by
  have L (i : ℕ) (p : 0 < i) (q : i < 4) : power D 48 i (val u.co) = 0 := by
    rw [power_val,val_zero,← zero_value]; exact h i p q
  obtain ⟨P⟩ := v.tower
  obtain ⟨c⟩ := P.choose (val_mem u) (L 1 (by decide) (by decide)) (L 2 (by decide) (by decide))
  obtain ⟨R⟩ := root_exists P.last.f
  rw [← val_zero,← product_compatible (composite_cycle c R) u (composite_read c R)]
  exact composite_product c R v

end Zone

end Barratt.Sym
