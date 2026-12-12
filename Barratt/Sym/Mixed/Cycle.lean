import Barratt.Sym.Q.Bridge

/-! Cycles which vanish on both coordinate axes. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


variable {u v : Op (prod S T)}

structure Trim (r : ℕ) (u : Op (prod S T)) extends Cycle r u where
  l : rest (axis S T) u = 0
  r' : rest (other S T) u = 0

theorem Trim.pruned (h : Cycle r u) : Trim r (prune u) :=
  ⟨⟨prune_dim h.dim,prune_red h.red,by
    rw [prune_diff,h.closed,prune,rest_zero,rest_zero,rest_zero,rest_zero,add_zero,add_zero]⟩,
    prune_axis h.red,prune_other h.red⟩

theorem Trim.add (h : Trim r u) (g : Trim r v) : Trim r (u+v) :=
  ⟨h.toCycle.add g.toCycle,by rw [rest_add,h.l,g.l,add_zero],
    by rw [rest_add,h.r',g.r',add_zero]⟩

theorem Trim.swap (h : Trim r u) : Trim r (rest (Sym.swap T S) u) :=
  ⟨h.toCycle.rest _,h.r',h.l⟩

theorem Trim.square (h : Trim r u) (i : ℕ) : Trim (r+i) (Sym.square r i u) :=
  ⟨h.toCycle.square i,by rw [rest_square,h.l,Adem.square_zero],
    by rw [rest_square,h.r',Adem.square_zero]⟩

theorem Trim.cross {x : Op S} {y : Op T} (h : Cycle i x) (g : Cycle j y) :
    Trim (i+j) (Sym.cross x y) := by
  refine ⟨h.cross g,?_,?_⟩
  · rw [Sym.cross,rest_mult]
    change mult 0 x (rest (Map.zero S T) y) = 0
    rw [g.red.zero_map,mult_zero]
  · rw [Sym.cross,rest_mult]
    change mult 0 (rest (Map.zero T S) x) y = 0
    rw [h.red.zero_map,zero_mult]

theorem Trim.cop {x : Op S} (a : Law S) (h : Cycle r x) : Trim r (a.cop x) :=
  ⟨a.cop_cycle h,a.cop_axis h.red,a.cop_other h.red⟩

theorem Trim.pre (h : Trim r u) (f : Map U S) (g : Map V T) :
    Trim r (rest (((left U V).then f).pair ((right U V).then g)) u) := by
  refine ⟨h.toCycle.rest _,?_,?_⟩
  · have E : (axis U V).then (((left U V).then f).pair ((right U V).then g)) =
        f.then (axis S T) := Map.ext (fun _ => Prod.ext rfl g.base)
    rw [rest_rest,E,← rest_rest,h.l,rest_zero]
  · have E : (other U V).then (((left U V).then f).pair ((right U V).then g)) =
        g.then (other S T) := Map.ext (fun _ => Prod.ext f.base rfl)
    rw [rest_rest,E,← rest_rest,h.r',rest_zero]

end Barratt.Sym
