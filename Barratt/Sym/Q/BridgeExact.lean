import Barratt.Sym.Mixed.Cycle

/-! The mixed summand is exactly the mixed cohomology downstairs
in the linear range of the two upper spaces. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Q
open Steen.Space
variable {u v w : Op S} {x y : Op (loops S k)}

variable {z : Classes (space (prod S T) k)}
variable {z₁ z₂ : Op (prod (loops S k) (loops T k))}

theorem bridge_lift (a : Stages S k d) (b : Stages T k p) (pr : 0 < r)
    (l : r+k+1 < (d+k)+(p+k)) (h : z ∈ group (space (prod S T) k) (r+k+1)) :
    ∃ w, Trim r w ∧ bridge S T k r (cls w) = cut S T k z := by
  have E := cut_upper a.clean b.clean b.finite a.starts b.starts h l
  obtain ⟨y,hy,ey⟩ := Cof.exact_at (f := epsilon (prod S T) k) pr (cut_mem h) E
  let v := rest (both S T k) y
  have B : bridge S T k r (cls v) = cut S T k z := by
    rw [bridge_eq,rest_rest,together_both,rest_id]; exact ey
  exact ⟨prune v,Trim.pruned (hy.rest _),by rw [← bridge_cut pr (hy.rest _),B,
    cut_fixed (cut_axis h) (cut_other h)]⟩

theorem bridge_detect (a : Stages S k d) (b : Stages T k p) (pr : 0 < r)
    (l : r+k < (d+k)+(p+k)) (h : Trim r z₁)
    (e : bridge S T k r (cls z₁) = 0) : cls z₁ = 0 := by
  have E : cls (rest (together S T k) z₁) = 0 := by
    refine detect_bottom a b pr l (h.toCycle.rest _) e ?_ ?_
    · rw [← both_axis,← rest_rest,rest_rest (both _ _ _),both_together,rest_id,h.l,map_zero]
    · rw [← both_other,← rest_rest,rest_rest (both _ _ _),both_together,rest_id,h.r',map_zero]
  have F := congrArg (res (both S T k)) E
  rwa [res_cls,rest_rest,both_together,rest_id,map_zero] at F

theorem bridge_inj (a : Stages S k d) (b : Stages T k p) (pr : 0 < r)
    (l : r+k < (d+k)+(p+k)) (h : Trim r z₁) (g : Trim r z₂)
    (e : bridge S T k r (cls z₁) = bridge S T k r (cls z₂)) : cls z₁ = cls z₂ := by
  rw [← rev_add,← map_add]
  exact bridge_detect a b pr l (h.add g) (by rw [map_add,map_add,e,add_self])

theorem cut_polar (a : Law S) {w : Classes (space S k)} (h : w ∈ group (space S k) n) :
    cut S S k (polar k a w) = polar k a w := by
  have g : (axis S S).then a.plus = ident S := Map.ext (fun x => a.unitR x)
  have f : (other S S).then a.plus = ident S := Map.ext (fun x => a.unitL x)
  apply cut_fixed
  · rw [polar_eq,map_add,map_add,act_comp,act_comp,act_comp,g,
      show (axis S S).then (left S S) = ident _ from rfl,
      show (axis S S).then (right S S) = Map.zero S S from rfl,
      act_zero _ h,add_zero,add_self]
  · rw [polar_eq,map_add,map_add,act_comp,act_comp,act_comp,f,
      show (other S S).then (right S S) = ident _ from rfl,
      show (other S S).then (left S S) = Map.zero S S from rfl,
      act_zero _ h,zero_add,add_self]

end Q

end Barratt.Sym
