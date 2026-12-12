import Barratt.Sym.LoopProduct

/-! A mixed class supported on the bottom cannot come from an upper
class in the linear range. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Q
open Steen.Space
variable {u v w : Op S} {x y : Op (loops S k)}

theorem low_split {z : Op (prod S T)} (cs : Table.Clean S) (ct : Table.Clean T)
    (ft : FiniteType T) (g : Starts S d) (b : Starts T p)
    (h : Cycle r z) (l : r < d+p) :
    cls z = cls (rest (left S T) (rest (axis S T) z) +
      rest (right S T) (rest (other S T) z)) := by
  obtain ⟨ι,_,⟨t⟩⟩ := ft.table r
  have hv := (h.rest (axis S T)).rest (left S T)
  have hw := (h.rest (other S T)).rest (right S T)
  apply rev_add.mp
  rw [← map_add]
  apply t.mixed_lower cs ct g b (le_refl r) l (h.add (hv.add hw))
  · rw [rest_add,rest_add]
    change rest (axis S T) z + (rest (axis S T) z + rest (Map.zero S _) (rest (other S T) z)) = 0
    rw [(h.red.rest (other S T)).zero_map,add_zero,cancel]
  · rw [rest_add,rest_add]
    change cls (rest (other S T) z +
      (rest (Map.zero T _) (rest (axis S T) z) + rest (other S T) z)) = 0
    rw [(h.red.rest (axis S T)).zero_map,zero_add,cancel,map_zero]

theorem detect_bottom (a : Stages S k d) (b : Stages T k p) (pr : 0 < r)
    (l : r+k < (d+k)+(p+k)) {z : Op (loops (prod S T) k)} (h : Cycle r z)
    (e : down (prod S T) k r (cls z) = 0)
    (g : cls (rest (within (axis S T) k) z) = 0)
    (g' : cls (rest (within (other S T) k) z) = 0) : cls z = 0 := by
  obtain ⟨w,hw,ew⟩ := (Cof.delta_exact (epsilon _ _) pr h).mp e
  have E := low_split a.clean b.clean b.finite a.starts b.starts hw l
  have F := slope_congr hw.red
    (((hw.red.rest (axis S T)).rest _).add ((hw.red.rest (other S T)).rest _)) E k
  change cls z = cls (slope k w) at ew
  rw [slope_add,slope_rest,slope_rest,slope_rest,slope_rest] at F
  rw [← res_cls,ew,res_cls] at g g'
  rw [ew,F,map_add,← res_cls,← res_cls (within (right _ _) _),g,g',map_zero,map_zero,zero_add]

theorem detect_cop (a : Stages S k d) (pr : 0 < r) (l : r+k < (d+k)+(d+k))
    (h : Cycle r x)
    (e : down (prod S S) k r (cls (rest (together S S k) (a.bottom.law.cop x))) = 0) :
    cls (a.bottom.law.cop x) = 0 := by
  let y := a.bottom.law.cop x
  have E : cls (rest (together S S k) y) = 0 := by
    refine detect_bottom a a pr l ((a.bottom.law.cop_cycle h).rest _) e ?_ ?_
    · rw [← both_axis,← rest_rest,rest_rest (both _ _ _),both_together,rest_id,
        a.bottom.law.cop_axis h.red,map_zero]
    · rw [← both_other,← rest_rest,rest_rest (both _ _ _),both_together,rest_id,
        a.bottom.law.cop_other h.red,map_zero]
  have T := congrArg (res (both S S k)) E
  rwa [res_cls,rest_rest,both_together,rest_id,map_zero] at T

end Q

end Barratt.Sym
