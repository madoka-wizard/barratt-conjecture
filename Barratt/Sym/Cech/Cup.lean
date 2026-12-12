import Barratt.Sym.AltQuot

/-! Face formulas for the tensor obstruction. A class supported on the
bottom object gives its reduced coproduct. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Cech
variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r : ℕ}

variable (a : Law S)

theorem double_zero (x : (prod (L S) (L S)).el X) :
    ((double a).app x).1 0 = (P S).pt :=
  values_cast a ((single S).app x.1) x.2 (0 : Fin 2)

theorem double_one (x : (prod (L S) (L S)).el X) :
    ((double a).app x).1 1 = x.1.1 :=
  values_cast a ((single S).app x.1) x.2 (1 : Fin 2)

theorem double_two (x : (prod (L S) (L S)).el X) :
    ((double a).app x).1 2 = (a.onL.plus.app x).1 :=
  values_last a ((single S).app x.1) x.2

def cut (a : Law S) (i : ℕ) := (double a).then (face S 1 i)

theorem at_two {f g : Map T (nerve S 1)}
    (z : ∀ ⦃X : Type⦄ (x : T.el X), (f.app x).1 0 = (g.app x).1 0)
    (w : ∀ ⦃X : Type⦄ (x : T.el X), (f.app x).1 1 = (g.app x).1 1) : f = g := by
  apply Map.ext
  intro X x
  apply Subtype.ext
  funext j
  have E : j.val = 0 ∨ j.val = 1 := by omega
  rcases E with e|e
  · rw [show j = 0 from Fin.ext e]; exact z x
  · rw [show j = 1 from Fin.ext e]; exact w x

theorem cut_one : cut a 1 = a.onL.plus.then (single S) :=
  at_two (fun ⦃_⦄ x => double_zero a x) (fun ⦃_⦄ x => double_two a x)

theorem cut_two : cut a 2 = (left (L S) (L S)).then (single S) :=
  at_two (fun ⦃_⦄ x => double_zero a x) (fun ⦃_⦄ x => double_one a x)

theorem cut_offset : (cut a 0).then (offset a 0) = right _ _ := by
  apply Map.ext
  intro X x
  apply Subtype.ext
  change bin a.onP.sub (((double a).app x).1 1) (((double a).app x).1 2) = x.2.1
  rw [double_one,double_two]; exact a.onP.undo _ _

theorem cut_first : (cut a 0).then (part S 1 0) = (left _ _).then (inside S) :=
  Map.ext (fun x => double_one a x)
theorem cut_last : (cut a 0).then (part S 1 1) = a.onL.plus.then (inside S) :=
  Map.ext (fun x => double_two a x)

theorem obstruction_eq (v : Op (nerve S 1)) :
    obstruction a v = cls (rest (cut a 0) v +
      rest a.onL.plus (rest (single S) v) + rest (left _ _) (rest (single S) v)) := by
  simp only [obstruction,alt,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,
    rest_add,rest_rest]
  rw [← cut_one,← cut_two]; rfl

theorem obstruction_offset (y : Op (L S)) :
    obstruction a (rest (offset a 0) y) = cls (a.onL.cop y) := by
  rw [obstruction_eq,rest_rest (cut a 0) (offset a 0),cut_offset,rest_rest (single S),
    single_offset,rest_id,Law.cop]
  congr 1; abel

theorem obstruction_top {v : Op (nerve S 1)} (e : rest (single S) v = 0) :
    obstruction a v = cls (rest (cut a 0) v) := by
  rw [obstruction_eq,e,rest_zero,rest_zero,add_zero,add_zero]

end Cech

end Barratt.Sym

end

/-! Ordered cup products in the top object realize pure tensors. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Cech
variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r : ℕ}

variable {p q : ℕ} {u w : Op S} (a : Law S)

def top (u w : Op S) := mult 0 (alt (climb u)) (rest (part S 1 0) (rise w))

theorem alt_climb (u : Op S) :
    alt (climb u) = rest (part S 1 1) (rise u) + rest (part S 1 0) (rise u) := by
  rw [alt_first]; rfl

theorem alt_climb_cup (h : Degree (p+1) u) (w : Op S) :
    alt (climb (mult 0 u w)) = mult 0 (alt (climb u)) (rest (dest S 1) w) := by
  have E : (part S 1 1).then (endPt S) = dest S 1 := Map.ext (fun x => x.2 _ _)
  rw [alt_climb,rise_cup h,rest_mult,rest_mult,rest_rest (part S 1 1) (endPt S),
    E,alt_climb,mult_add]; rfl

theorem top_lift (h : Cycle (p+1) u) (g : Cycle (q+1) w) :
    Lift (p+q) (mult 0 u w) 0 (top u w) := by
  have hu : Degree p (alt (climb u)) := dim_alt (h.dim.rise.rest _)
  have hw := g.dim.rise.rest (part S 1 0)
  have z : diff (alt (climb u)) = 0 := by rw [← alt_diff,diff_climb h.closed,alt_dest]
  refine ⟨hu.mult hw 0,?_,?_,?_⟩
  · have t : Normal (alt (climb u)) := Normal.alt (by intro i hi; omega)
    intro i hi X x e b
    rw [top,eval_mult,t i hi x e b,zero_higher]
  · rw [top,diff_prod (hu.grade (i := 0) rfl) (hw.grade (i := 0) rfl),z,zero_mult,zero_add,
      ← rest_diff,diff_rise g.closed,alt_climb_cup h.dim]; rfl
  · rw [top,rest_mult,rest_rest (single S) (part S 1 0)]
    change mult 0 _ (rest (Map.zero (L S) (P S)) (rise w)) = _
    rw [g.red.rise.zero_map,mult_zero]

theorem obstruction_cup (f : FiniteType (L S)) (c : Starts (L S) d)
    (h : Cycle (p+1) u) (g : Cycle (q+1) w) (l : p < 2*d) :
    obstruction a (top u w) = cls (cross (flow w) (flow u)) := by
  rw [obstruction_top a (top_lift h g).low,top,rest_mult,alt_climb,rest_add,
    rest_rest (cut a 0) (part S 1 1),cut_last,rest_rest (cut a 0) (part S 1 0),cut_first,
    ← rest_rest,← rest_rest,← flow_def,rest_rest (cut a 0) (part S 1 0),cut_first,
    ← rest_rest,← flow_def]
  have e := a.onL.primitive_iff.mp (a.onL.cop_low (clean_L S) f c h.flow l)
  have hu := (h.flow.rest a.onL.plus).add (h.flow.rest (left (L S) (L S)))
  have hv := h.flow.rest (right (L S) (L S))
  have hw := g.flow.rest (left (L S) (L S))
  rw [hu.change_left ((clean_L S).prod (clean_L S)) hv hw _,hv.commute hw]
  · rfl
  · rw [map_add,e,map_add,add_right_comm,add_self,zero_add]

end Cech

end Barratt.Sym

end
