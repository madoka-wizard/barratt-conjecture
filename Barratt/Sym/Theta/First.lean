import Barratt.Sym.Theta.Flip
import Barratt.Sym.TwistComm
import Barratt.Sym.KInitial

/-! The second excess class supplies an input for the operation
after killing two specified primary operations. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y : Type} {n m i j k d r p q : ℕ}
namespace Theta
open Steen.Space
variable {u v w : Op S}

open Q

theorem universal_exists :
    ∃ z : Op (space (K 80) 32), Cycle 130 z ∧ Cof.fst z = square 80 50 (fund 80) ∧
      Cof.low z = 0 ∧ cls z = beta 32 48 2 (fund 80) :=
  beta_rep (k := 32) (p := 48) (r := 97) (by decide) (by decide : 0 < 2)
    (by decide) (fund_cycle 80)

def universal := universal_exists.choose

def input (f : Map S (K 80)) := rest (induced 32 f) universal

theorem input_cycle (f : Map S (K 80)) : Cycle 130 (input f) :=
  universal_exists.choose_spec.1.rest _

theorem input_fst (f : Map S (K 80)) :
    Cof.fst (input f) = square 80 50 (rest f (fund 80)) := by
  rw [input,fst_induced,universal,universal_exists.choose_spec.2.1,rest_square]

theorem input_low (f : Map S (K 80)) : Cof.low (input f) = 0 := by
  rw [input,low_induced,universal,universal_exists.choose_spec.2.2.1,rest_zero]

theorem input_cls (f : Map S (K 80)) : cls (input f) = beta 32 48 2 (rest f (fund 80)) := by
  rw [input,← res_cls,universal,universal_exists.choose_spec.2.2.2]
  exact act_beta f (k := 32) (p := 48) (by decide) (by decide : 0 < 2) (fund_cycle 80)

theorem input_nat (f : Map S (K 80)) (g : Map T S) :
    rest (induced 32 g) (input f) = input (g.then f) := by
  rw [input,input,rest_rest,induced_comp]

theorem exists_data (f : Map S (K 80))
    (e : cls (square 80 2 (rest f (fund 80))) = 0)
    (g : cls (square 81 2 (square 80 1 (rest f (fund 80)))) = 0) :
    ∃ a : Data (space S 32), a.val = input f := by
  have B := primary ((fund_cycle _).rest f) e g
  dsimp only at B
  rw [← input_cls] at B
  have h := input_cycle f
  have A : cls (first 0 (input f)) = 0 := by
    rw [first,h.identity_sq]; rw [op_cycle h] at B; exact B.1
  have C : cls (first 1 (input f)) = 0 := by
    have H := B.2.1
    rw [op_cycle h,op_cycle (h.square 1)] at H
    exact H
  have D : cls (first 2 (input f)) = 0 := by
    have H := B.2.2
    rw [op_cycle h,op_cycle (h.square 2)] at H
    exact H
  obtain ⟨a⟩ := witness_exists 0 h A
  obtain ⟨b⟩ := witness_exists 1 h C
  obtain ⟨c⟩ := witness_exists 2 h D
  exact ⟨⟨_,h,a,b,c⟩,rfl⟩

end Theta

end Barratt.Sym

end

/-! A preferred additivity primitive for the input and its interchange. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y : Type} {n m i j k d r p q : ℕ}
namespace Theta
open Steen.Space
variable {u v w : Op S}

open Q

variable (f : Map S (K 80)) (a : Law S)

def deviationQ (a : Law S) (z : Op (space S 32)) :=
  rest (induced 32 a.plus) z +
    (rest (induced 32 (left S S)) z + rest (induced 32 (right S S)) z)

theorem deviationQ_cycle : Cycle 130 (deviationQ a (input f)) := by
  have h := input_cycle f
  exact (h.rest _).add ((h.rest _).add (h.rest _))

theorem deviationQ_flip (e : a.cop (rest f (fund 80)) = 0) :
    rest (induced 32 (swap S S)) (deviationQ a (input f)) = deviationQ a (input f) := by
  have m : ((swap S S).then a.plus).then f = a.plus.then f := by
    apply classify_eq
    have H : rest a.plus (rest f (fund 80)) =
        rest (left S S) (rest f (fund 80)) + rest (right S S) (rest f (fund 80)) := by
      exact add_right_cancel (e.trans (cancel _).symm)
    change rest (swap S S) (rest a.plus (rest f (fund 80))) = rest a.plus (rest f (fund 80))
    rw [H,rest_add,add_comm]
    rfl
  rw [deviationQ,rest_add,rest_add,rest_rest,rest_rest,rest_rest,
    ← induced_comp,← induced_comp,← induced_comp,input_nat,input_nat f a.plus,m]
  rw [show (swap S S).then (left S S) = right S S from rfl,
    show (swap S S).then (right S S) = left S S from rfl,add_comm (rest (induced 32 (right S S)) _)]

theorem deviationQ_primitive (e : a.cop (rest f (fund 80)) = 0) :
    let u := rest f (fund 80)
    ∃ t, Degree 129 t ∧ Reduced t ∧ diff t = deviationQ a (input f) ∧
      cls (t + rest (induced 32 (swap S S)) t) =
        Q.down (prod S S) 32 96
          (cls (mult 0 (slope 32 (rest (left S S) u)) (slope 32 (rest (right S S) u)))) := by
  let u := rest f (fund 80)
  have h := (fund_cycle _).rest f
  have H : rest a.plus u = rest (left S S) u + rest (right S S) u :=
    add_right_cancel (e.trans (cancel _).symm)
  obtain ⟨t,d,b,t',ft,lt⟩ := add_primitive (h.rest (left S S)) (h.rest (right S S))
    (deviationQ_cycle f a) (by
      simp only [deviationQ,Cof.fst_add,fst_induced,input_fst,rest_square]
      rw [H]) (by simp only [deviationQ,Cof.low_add,low_induced,input_low,rest_zero,add_zero])
  exact ⟨t,d,b,t',flip_primitive _ (h.rest (left S S)) (h.rest (right S S)) rfl rfl d b
    (by rw [t',deviationQ_flip f a e]) ft lt⟩

end Theta

end Barratt.Sym

end

/-! Polarization of a chosen value on the quadratic cofiber. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y : Type} {n m i j k d r p q : ℕ}
namespace Theta
open Steen.Space
variable {u v w : Op S}

open Q

variable {f : Map S (K 80)} {a : Law S} {c : Data (space S 32)}

def Symmetric (a : Law S) (c : Data (space S 32)) : Prop :=
  act 32 a.plus (cls c.a.co) =
    act 32 (swap S S) (act 32 a.plus (cls c.a.co))

theorem together_cross {k : ℕ} (u v : Op (loops S k)) :
    rest (together S S k) (cross u v) =
      mult 0 (rest (within (left S S) k) u) (rest (within (right S S) k) v) := by
  rw [cross,rest_mult]; rfl

theorem pass (e : a.cop (rest f (fund 80)) = 0) (v : c.val = input f)
    (b : Symmetric a c) :
    ∃ x y w : Op (space (prod S S) 32), Cycle 133 x ∧ Cycle 134 y ∧ Cycle 135 w ∧
      polar 32 a (cls c.theta) =
        op (space (prod S S) 32) 133 4 (cls x) + op (space (prod S S) 32) 134 3 (cls y) + op (space (prod S S) 32) 135 2 (cls w) ∧
      cls x + act 32 (swap S S) (cls x) =
        op (space (prod S S) 32) 129 4 (Q.down (prod S S) 32 96 (cls (rest (together S S 32) (cross (slope 32 (rest f (fund 80))) (slope 32 (rest f (fund 80))))))) := by
  obtain ⟨t,d,r,dt,ft⟩ := deviationQ_primitive f a e
  have E : diff t = deviationQ a c.val := by rw [v,dt]
  have st : rest (induced 32 (swap S S)) (diff t) = diff t := by
    rw [dt,deviationQ_flip f a e]
  have R := c.interchange (induced 32 a.plus) (induced 32 (left S S))
    (induced 32 (right S S)) (induced 32 (swap S S)) d r E
    (by rw [← induced_comp]; rfl) (by rw [← induced_comp]; rfl) st b
  rw [ft,slope_rest 32 (left S S),slope_rest 32 (right S S)] at R
  rw [together_cross,polar_eq]
  unfold act
  exact R

end Theta

end Barratt.Sym

end

/-! A concrete pair of equations on the product of the bottom stages.
All upper and unmixed ambiguities have been eliminated. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y : Type} {n m i j k d r p q : ℕ}
namespace Theta
open Steen.Space
variable {u v w : Op S}

open Q

variable {f : Map S (K 80)} {a : Stages S 32 48} {c : Data (space S 32)}

def combination (x y z : Op S) := square 100 4 x + square 101 3 y + square 102 2 z

theorem combination_trim {x y z : Op (prod S T)} (h : Trim 100 x)
    (g : Trim 101 y) (e : Trim 102 z) : Trim 104 (combination x y z) :=
  ((h.square 4).add (g.square 3)).add (e.square 2)

theorem cut_bridge_sq {u : Op (prod (loops S k) (loops T k))} (p : 0 < r)
    (h : Trim r u) (i : ℕ) :
    cut S T k (op _ (r+k+1) i (bridge S T k r (cls u))) =
      bridge S T k (r+i) (cls (square r i u)) := by
  have E : bridge S T k r (cls u) ∈ group (space (prod S T) k) (r+k+1) :=
    (Cof.delta_rep _ p (h.toCycle.rest _)).mem
  rw [cut_sq E,cut_fixed (by rw [bridge_axis p h.toCycle,h.l,map_zero,map_zero])
    (by rw [bridge_other p h.toCycle,h.r',map_zero,map_zero]),bridge_sq p h.toCycle]

theorem low (e : a.law.cop (rest f (fund 80)) = 0) (v : c.val = input f)
    (b : Symmetric a.law c) :
    ∃ x y w : Op (prod (loops S 32) (loops S 32)), Trim 100 x ∧ Trim 101 y ∧ Trim 102 w ∧
      polar 32 a.law (cls c.theta) = bridge S S 32 104 (cls (combination x y w)) ∧
      cls (x + rest (swap _ _) x) =
        cls (square 96 4 (cross (slope 32 (rest f (fund 80))) (slope 32 (rest f (fund 80))))) := by
  obtain ⟨x,y,w,hx,hy,hw,E,D⟩ := pass e v b
  obtain ⟨X,p,ex⟩ := bridge_lift a a (by decide : 0 < 100) (by decide) hx.mem
  obtain ⟨Y,q,ey⟩ := bridge_lift a a (by decide : 0 < 101) (by decide) hy.mem
  obtain ⟨W,r,ew⟩ := bridge_lift a a (by decide : 0 < 102) (by decide) hw.mem
  refine ⟨X,Y,W,p,q,r,?_,?_⟩
  · have F := congrArg (cut S S 32) E
    rw [cut_polar _ c.theta_cycle.mem,map_add,map_add,cut_sq hx.mem,cut_sq hy.mem,cut_sq hw.mem,
      ← ex,← ey,← ew] at F
    have H := bridge_sq (k := 32) (by decide : 0 < 100) p.toCycle 4
    have G := bridge_sq (k := 32) (by decide : 0 < 101) q.toCycle 3
    have J := bridge_sq (k := 32) (by decide : 0 < 102) r.toCycle 2
    norm_num only [Nat.reduceAdd] at H G J
    rw [H,G,J] at F
    rw [combination,map_add,map_add,map_add,map_add]; exact F
  · have h := ((fund_cycle _).rest f).slope (n := 48) (k := 32)
    have hc : Trim 96 (cross (slope 32 (rest f (fund 80))) (slope 32 (rest f (fund 80)))) :=
      Trim.cross h h
    apply bridge_inj a a (by decide : 0 < 100) (by decide) (p.add p.swap) (hc.square 4)
    rw [← bridge_eq] at D
    rw [map_add,map_add,← bridge_swap (by decide) p.toCycle,ex,← cut_swap,← map_add,D]
    exact cut_bridge_sq (by decide) hc 4

end Theta

end Barratt.Sym

end

/-! The two-relation universal space for the secondary calculation. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y : Type} {n m i j k d r p q : ℕ}
namespace Theta
open Steen.Space
variable {u v w : Op S}

open Q

namespace StageOne

def weight : Bool → ℕ
  | false => 81
  | true => 82

def attach : Attach (K 80) weight where
  rel
    | false => square 80 2 (fund 80)
    | true => square 81 2 (square 80 1 (fund 80))
  cycle i := by
    cases i
    · exact (fund_cycle _).square 2
    · exact ((fund_cycle _).square 1).square 2

def upper := rest attach.proj (fund 80)
theorem upper_cycle : Cycle 80 upper := (fund_cycle _).rest _
def bottom := slope 32 upper
theorem bottom_cycle : Cycle 48 bottom := upper_cycle.slope (k := 32)

theorem weight_lower (i : Bool) : 81 ≤ weight i := by cases i <;> decide
theorem weight_upper (i : Bool) : weight i+1 < 2*80 := by cases i <;> decide

theorem k_comm (n : ℕ) : (swap _ _).then (kLaw n).plus = (kLaw n).plus :=
  Map.ext (fun x => Subtype.ext (add_comm x.2.1 x.1.1))

def twist : Attach.Twist attach (kLaw 80) :=
  Classical.choice (attach.twist_exists _ (clean_K _) (finite_K _) (em_starts _) weight_upper)

def stages : Stages attach.total 32 48 :=
  let v : Flexible (K 80) 33 := flexible_K (j := 79) (by decide)
  let a := attach.flexible v (by decide) (fun i => (by decide : 33 ≤ 81).trans (weight_lower i))
  a.stages twist.law (attach.finite (finite_K _)) (attach.clean (clean_K _))
    (attach.starts (clean_K _) (em_starts _) (fun i => (by decide : 80 ≤ 81).trans (weight_lower i)))

theorem cop_upper : stages.law.cop (rest attach.proj (fund 80)) = 0 := by
  change twist.law.cop (rest attach.proj (fund 80)) = _
  rw [twist.law_cop,Law.cop,kLaw_sum,cancel,rest_zero]

theorem rel_zero (i : Bool) : cls (rest attach.proj (attach.rel i)) = 0 :=
  zero_cls.mpr ⟨_,attach.prim_diff i⟩

theorem sq2 : cls (square 80 2 upper) = 0 := by
  rw [upper,← rest_square]; exact rel_zero false
theorem sq21 : cls (square 81 2 (square 80 1 upper)) = 0 := by
  rw [upper,← rest_square,← rest_square]; exact rel_zero true

theorem data_exists : ∃ c : Data (space attach.total 32), c.val = input attach.proj := exists_data attach.proj sq2 sq21

def data := data_exists.choose
theorem data_eq : data.val = input attach.proj := data_exists.choose_spec

theorem symmetric : Symmetric stages.law data := by
  have H : diff data.a.co = rest (induced 32 attach.proj) (first 0 universal) := by
    rw [data.a.eq,data_eq,first_nat]; rfl
  exact twist.comm (k := 32) (r := 100) (j := 48) (u := data.a.co) (w := first 0 universal) (clean_K _) (finite_K _) (em_starts _) (fun i => Nat.lt_of_succ_lt (weight_upper i))
    (k_comm 80) stages (fun i => (by decide : 0 < 81).trans_le (weight_lower i))
    (by decide : 0 < 100) data.a.dim data.a.red H

theorem polarization :
    ∃ x y w : Op (prod (loops attach.total 32) (loops attach.total 32)), Trim 100 x ∧ Trim 101 y ∧ Trim 102 w ∧
      polar 32 stages.law (cls data.theta) = bridge attach.total attach.total 32 104 (cls (combination x y w)) ∧
      cls (x + rest (swap _ _) x) = cls (square 96 4 (cross bottom bottom)) :=
  low (f := attach.proj) (a := stages) (c := data) cop_upper data_eq symmetric

end StageOne

end Theta

end Barratt.Sym

end

/-! The two-relation space creates no new degree-49 class at the
bottom. This removes a possible seventh-excess ambiguity. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y : Type} {n m i j k d r p q : ℕ}
namespace Theta
open Steen.Space
variable {u v w : Op S}

open Q

namespace StageOne

theorem lower (i : Bool) : 80 ≤ weight i := (by decide : 80 ≤ 81).trans (weight_lower i)

theorem gem_test {x y : Op (Gem weight)} (h : Cycle 81 x) (g : Cycle 81 y)
    (e : cls (rest (Grid.put (fun i => K (weight i)) false) x) =
      cls (rest (Grid.put (fun i => K (weight i)) false) y)) : cls x = cls y := by
  apply Grid.detects (fun i => clean_K (weight i)) (fun i => finite_K (weight i))
    (d := 80) (fun i {_ _} p => em_starts _ (lt_of_lt_of_le p (lower i))) h g (by decide)
  intro i
  cases i
  · exact e
  · rw [em_starts _ (by decide : 81 < weight true) (h.rest _),
      em_starts _ (by decide : 81 < weight true) (g.rest _)]

theorem gem_first {x : Op (Gem weight)} (h : Cycle 81 x) :
    cls x = 0 ∨ cls x = cls (gen weight false) := by
  rcases Index.initial (by decide : 0 < 81)
      (h.rest (Grid.put (fun i => K (weight i)) false)) with e|e
  · left
    rw [← map_zero (cls (S := Gem weight))]
    exact gem_test h (Cycle.zero _ _) (by rw [rest_zero,map_zero]; exact e)
  · right
    refine gem_test h (gen_cycle weight false) ?_
    rw [gen,rest_rest,Grid.put_self,rest_id]; exact e

theorem upper49 {y : Op attach.total} (h : Cycle 81 y) :
    cls y = 0 ∨ cls y = cls (square 80 1 upper) := by
  have E : cls (rest attach.inc y) = 0 := by
    rcases gem_first (h.rest attach.inc) with e|e
    · exact e
    have d : Degree 81 (y+attach.prim false) := h.dim.add (attach.prim_dim false)
    have D : diff (y+attach.prim false) = rest attach.proj (attach.rel false) := by
      rw [diff_add,h.closed,attach.prim_diff,zero_add]
    obtain ⟨z,_,_,ez,_⟩ := attach.linear (clean_K _) (em_starts _) lower d
      (h.red.add (attach.prim_red false)) D
      (by rw [rest_add,map_add,attach.inc_prim,e,add_self]) (by decide)
    exact False.elim (Index.square_nonzero (by decide : 0 < 2) (by decide : 2 ≤ 80)
      (zero_cls.mpr ⟨z,ez⟩))
  obtain ⟨z,hz,ez⟩ := attach.from_base (clean_K _) (em_starts _) lower h E (by decide)
  rw [ez,← res_cls]
  rcases Index.next (by decide : 1 < 80) hz with g|g
  · left; rw [g,map_zero]
  · right; rw [g,res_cls,rest_square]; rfl

theorem first49 {y : Op (loops attach.total 32)} (h : Cycle 49 y) :
    cls y = 0 ∨ cls y = cls (square 48 1 bottom) := by
  obtain ⟨z,hz,ez⟩ := stages.surj h (by decide)
  rcases upper49 hz with g|g
  · left
    rw [ez,slope_congr hz.red (Reduced.zero _) (by rw [g,map_zero]),slope_zero,map_zero]
  · right
    rw [ez,slope_congr hz.red (upper_cycle.square 1).red g,slope_square
      (n := 48) (k := 32) upper_cycle.dim upper_cycle.red]; rfl

end StageOne

end Theta

end Barratt.Sym

end
