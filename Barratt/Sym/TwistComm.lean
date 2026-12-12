import Barratt.Sym.Attach

/-! A choice of normalized primitives gives a multiplication and
a left division on the extension. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


variable {ι : Type} {a : ι → ℕ}
namespace Attach
variable (b : Attach S a)

structure Twist (m : Law S) where
  co : ι → Op (prod S S)
  dim : ∀ i, Degree (a i) (co i)
  red : ∀ i, Reduced (co i)
  eq : ∀ i, diff (co i) = m.cop (b.rel i)
  l : ∀ i, rest (axis S S) (co i) = 0
  r : ∀ i, rest (other S S) (co i) = 0

theorem twist_exists (m : Law S) (c : Table.Clean S) (f : FiniteType S)
    (h : Starts S d) (e : ∀ i, a i+1 < 2*d) : Nonempty (Twist b m) := by
  choose v hv rv ev lv xv using fun i => mixed_primitive (m.cop_cycle (b.cycle i))
    (m.cop_low c f h (b.cycle i) (e i))
    (m.cop_axis (b.cycle i).red) (m.cop_other (b.cycle i).red)
  exact ⟨v,hv,rv,ev,lv,xv⟩

namespace Twist
variable {b} {m : Law S} (t : Twist b m)

def term (t : Twist b m) (x y : Map T b.total) (z : Map T S) (i : ι) :=
  rest x (b.prim i) + rest y (b.prim i) + rest ((x.then b.proj).pair z) (t.co i)

theorem term_dim (x y : Map T b.total) (z : Map T S) (i : ι) : Degree (a i) (t.term x y z i) :=
  (((b.prim_dim i).rest _).add ((b.prim_dim i).rest _)).add ((t.dim i).rest _)

theorem term_red (x y : Map T b.total) (z : Map T S) (i : ι) : Reduced (t.term x y z i) :=
  (((b.prim_red i).rest _).add ((b.prim_red i).rest _)).add ((t.red i).rest _)

theorem term_diff (x y : Map T b.total) (z : Map T S) (i : ι) :
    diff (t.term x y z i) =
      rest (y.then b.proj) (b.rel i) +
        (rest (((x.then b.proj).pair z).then m.plus) (b.rel i) + rest z (b.rel i)) := by
  simp only [term,diff_add,← rest_diff,b.prim_diff,t.eq,Law.cop,rest_add,rest_rest]
  change rest (x.then b.proj) (b.rel i) + rest (y.then b.proj) (b.rel i) +
    (rest (((x.then b.proj).pair z).then m.plus) (b.rel i) +
      (rest (x.then b.proj) (b.rel i) + rest z (b.rel i))) = _
  funext j v; simp only [Pi.add_apply]; grind

def pairBase (b : Attach S a) :=
  ((left b.total b.total).then b.proj).pair ((right b.total b.total).then b.proj)

def plus (t : Twist b m) : Binary b.total :=
  b.lift ((pairBase b).then m.plus) (t.term (left _ _) (right _ _) ((right _ _).then b.proj))
    (t.term_dim _ _ _) (t.term_red _ _ _) (fun i => by
      rw [term_diff,add_left_comm,cancel,add_zero]; rfl)

theorem undo (x y : Map T S) : (x.pair ((x.pair y).then m.plus)).then m.sub = y :=
  Map.ext (fun v => m.undo (x.app v) (y.app v))

theorem redo (x y : Map T S) : (x.pair ((x.pair y).then m.sub)).then m.plus = y :=
  Map.ext (fun v => m.redo (x.app v) (y.app v))

def sub (t : Twist b m) : Binary b.total :=
  b.lift ((pairBase b).then m.sub) (t.term (left _ _) (right _ _) ((pairBase b).then m.sub))
    (t.term_dim _ _ _) (t.term_red _ _ _) (fun i => by
      rw [term_diff,pairBase,redo,← add_assoc,cancel,zero_add])

theorem plus_base (x y : Map T b.total) :
    ((x.pair y).then t.plus).then b.proj = ((x.then b.proj).pair (y.then b.proj)).then m.plus :=
  rfl

theorem sub_base (x y : Map T b.total) :
    ((x.pair y).then t.sub).then b.proj = ((x.then b.proj).pair (y.then b.proj)).then m.sub :=
  rfl

theorem plus_co (x y : Map T b.total) (i : ι) :
    rest ((x.pair y).then t.plus) (b.prim i) =
      rest x (b.prim i) + rest y (b.prim i) + rest ((x.then b.proj).pair (y.then b.proj)) (t.co i) := by
  rw [← rest_rest,plus,lift_prim,term,rest_add,rest_add]; rfl

theorem sub_co (x y : Map T b.total) (i : ι) :
    rest ((x.pair y).then t.sub) (b.prim i) =
      rest x (b.prim i) + rest y (b.prim i) +
      rest ((x.then b.proj).pair (((x.then b.proj).pair (y.then b.proj)).then m.sub)) (t.co i) := by
  rw [← rest_rest,sub,lift_prim,term,rest_add,rest_add]; rfl

end Twist

end Attach

end Barratt.Sym

end

/-! The two unit and cancellation laws hold strictly at every label. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


variable {ι : Type} {a : ι → ℕ}
namespace Attach
variable (b : Attach S a)

namespace Twist
variable {b} {m : Law S} (t : Twist b m)

theorem leftUnit (x : Map T b.total) : ((Map.zero T _).pair x).then t.plus = x := by
  apply b.eq
  · rw [plus_base]
    exact Map.ext (fun v => m.unitL (b.proj.app (x.app v)))
  · intro i
    rw [plus_co,(b.prim_red i).zero_map,zero_add]
    change rest x (b.prim i) + rest ((x.then b.proj).then (other S S)) (t.co i) = _
    rw [← rest_rest,t.r,rest_zero,add_zero]

theorem rightUnit (x : Map T b.total) : (x.pair (Map.zero T _)).then t.plus = x := by
  apply b.eq
  · rw [plus_base]
    exact Map.ext (fun v => m.unitR (b.proj.app (x.app v)))
  · intro i
    rw [plus_co,(b.prim_red i).zero_map,add_zero]
    change rest x (b.prim i) + rest ((x.then b.proj).then (axis S S)) (t.co i) = _
    rw [← rest_rest,t.l,rest_zero,add_zero]

theorem undo_total (x y : Map T b.total) :
    (x.pair ((x.pair y).then t.plus)).then t.sub = y := by
  apply b.eq
  · rw [sub_base,plus_base,undo]
  · intro i
    rw [sub_co,plus_co,plus_base,undo]
    funext j v; simp only [Pi.add_apply]; grind

theorem redo_total (x y : Map T b.total) :
    (x.pair ((x.pair y).then t.sub)).then t.plus = y := by
  apply b.eq
  · rw [plus_base,sub_base,redo]
  · intro i
    rw [plus_co,sub_co,sub_base]
    funext j v; simp only [Pi.add_apply]; grind

def law (t : Twist b m) : Law b.total where
  plus := t.plus
  sub := t.sub
  unitL ⦃_⦄ x := congrArg (fun z => z.app x) (t.leftUnit (ident _))
  unitR ⦃_⦄ x := congrArg (fun z => z.app x) (t.rightUnit (ident _))
  undo ⦃_⦄ x y := congrArg (fun z => z.app (x,y)) (t.undo_total (left _ _) (right _ _))
  redo ⦃_⦄ x y := congrArg (fun z => z.app (x,y)) (t.redo_total (left _ _) (right _ _))

theorem law_proj : t.law.plus.then b.proj = (pairBase b).then m.plus := rfl
theorem law_prim (i : ι) : rest t.law.plus (b.prim i) =
    rest (left _ _) (b.prim i) + rest (right _ _) (b.prim i) + rest (pairBase b) (t.co i) :=
  t.plus_co (left _ _) (right _ _) i

theorem law_cop (u : Op S) : t.law.cop (rest b.proj u) = rest (pairBase b) (m.cop u) := by
  rw [Law.cop,Law.cop,rest_add,rest_add]; rfl

end Twist

end Attach

end Barratt.Sym

end

/-! Symmetry in cohomology for primitive coordinates pulled back
to the product, even though multiplication is only commutative
on the base. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


variable {ι : Type} {a : ι → ℕ}
namespace Attach
variable (b : Attach S a)

namespace Twist
variable {b} {m : Law S} (t : Twist b m)

variable (c : Table.Clean S) (f : FiniteType S) (h : Starts S d) (l : ∀ i, a i < 2*d)
variable (e : (swap S S).then m.plus = m.plus)

include c f h l e in
theorem co_comm (i : ι) : cls (t.co i) = cls (rest (swap S S) (t.co i)) := by
  rw [← rev_add,← map_add]
  have C : Cycle (a i) (t.co i + rest (swap S S) (t.co i)) := by
    refine ⟨(t.dim i).add ((t.dim i).rest _),(t.red i).add ((t.red i).rest _),?_⟩
    rw [diff_add,← rest_diff,t.eq,Law.cop,rest_add,rest_add,rest_rest,e]
    change _ + (rest m.plus _ + (rest (right S S) (b.rel i) + rest (left S S) (b.rel i))) = _
    rw [add_comm (rest (right S S) _),cancel]
  apply mixed_low c c f h h C (by have := l i; omega)
  · rw [rest_add,t.l,zero_add]; exact t.r i
  · rw [rest_add,t.r,zero_add]; exact t.l i

include e in
theorem flip_proj : ((swap _ _).then t.law.plus).then b.proj = t.law.plus.then b.proj := by
  rw [Grid.comp,t.law_proj]
  change ((pairBase b).then (swap S S)).then m.plus = _
  rw [Grid.comp,e]

include c f h l e in
theorem flip_prim (i : ι) :
    cls (rest t.law.plus (b.prim i)) =
      cls (rest ((swap _ _).then t.law.plus) (b.prim i)) := by
  rw [← rest_rest (swap _ _) t.law.plus,t.law_prim,rest_add,rest_add,map_add,map_add _ (rest _ _ + _)]
  have C := congrArg (res (pairBase b)) (t.co_comm c f h l e i)
  apply congrArg₂ (·+·) _ C
  rw [add_comm]
  rfl

include c f h l e in
theorem comm [Finite ι] (A : Stages b.total k j) (pa : ∀ i, 0 < a i) (pr : 0 < r)
    {u : Op (Q.space b.total k)} (hu : Degree (r+k+1) u) (ru : Reduced u)
    {w : Op (Q.space S k)} (du : diff u = rest (Q.induced k b.proj) w) :
    Q.act k t.law.plus (cls u) =
      Q.act k (swap _ _) (Q.act k t.law.plus (cls u)) := by
  rw [Q.act_comp]
  exact b.shift_equal pa A pr _ _ (t.flip_proj e).symm (t.flip_prim c f h l e) hu ru du

end Twist

end Attach

end Barratt.Sym

end
