import Barratt.Sym.Q.Tensor

/-! Taking a primitive that vanishes on both axes. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

variable {z : Op (prod S T)}

def prune (z : Op (prod S T)) :=
  z + (rest (left S T) (rest (axis S T) z) + rest (right S T) (rest (other S T) z))

theorem prune_dim (h : Degree n z) : Degree n (prune z) :=
  h.add (((h.rest _).rest _).add ((h.rest _).rest _))
theorem prune_red (h : Reduced z) : Reduced (prune z) :=
  h.add (((h.rest _).rest _).add ((h.rest _).rest _))
theorem prune_diff (z : Op (prod S T)) : diff (prune z) = prune (diff z) := by
  simp only [prune,diff_add,rest_diff]

theorem prune_axis (h : Reduced z) : rest (axis S T) (prune z) = 0 := by
  rw [prune,rest_add,rest_add]
  change rest (axis S T) z + (rest (axis S T) z + rest (Map.zero S _) (rest (other S T) z)) = 0
  rw [(h.rest _).zero_map,add_zero,cancel]

theorem prune_other (h : Reduced z) : rest (other S T) (prune z) = 0 := by
  rw [prune,rest_add,rest_add]
  change rest (other S T) z + (rest (Map.zero T _) (rest (axis S T) z) + rest (other S T) z) = 0
  rw [(h.rest _).zero_map,zero_add,cancel]

theorem mixed_primitive (h : Cycle (n+1) z) (e : cls z = 0)
    (l : rest (axis S T) z = 0) (r : rest (other S T) z = 0) :
    ∃ v, Degree n v ∧ Reduced v ∧ diff v = z ∧ rest (axis S T) v = 0 ∧ rest (other S T) v = 0 := by
  obtain ⟨u,hu,ru,eu⟩ := primitive h.dim h.red e
  exact ⟨prune u,prune_dim hu,prune_red ru,by rw [prune_diff,eu,prune,l,r,rest_zero,rest_zero,
    add_zero,add_zero],prune_axis ru,prune_other ru⟩

theorem mixed_low (cs : Table.Clean S) (ct : Table.Clean T) (ft : FiniteType T)
    (a : Starts S d) (b : Starts T k) (h : Cycle r z) (g : r < d+k)
    (l : rest (axis S T) z = 0) (w : rest (other S T) z = 0) : cls z = 0 := by
  obtain ⟨ι,_,⟨t⟩⟩ := ft.table r
  exact t.mixed_lower cs ct a b (le_refl r) g h l (by rw [w,map_zero])

end Barratt.Sym
