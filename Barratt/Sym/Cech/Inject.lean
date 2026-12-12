import Barratt.Sym.Flow

/-! A pair of cochains on the mapping cone of one evaluation map determines
a normalized primitive on the double overlap. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Cech
variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r : ℕ}

variable {x x' : Op S} {y y' : Op (L S)} {v v' : Op (nerve S 1)}
variable (a : Law S) (f : FiniteType (L S))

def climb (x : Op S) := rest (part S 0 0) (rise x)

theorem alt_first (z : Op (nerve S 0)) :
    alt z = rest (face S 0 0) z + rest (face S 0 1) z := by
  simp only [alt,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add]

theorem single_alt (z : Op (nerve S 0)) :
    rest (single S) (alt z) = rest ((inside S).then (diag S 0)) z +
      rest (Map.zero (L S) _) z := by
  have E (i : ℕ) (g : Map (L S) (P S)) (e : ∀ ⦃X : Type⦄ (x : (L S).el X),
      ((face S 0 i).app ((single S).app x)).1 0 = g.app x) :
      (single S).then (face S 0 i) = g.then (diag S 0) := by
    apply Map.ext
    intro X x
    apply Subtype.ext
    funext j
    rw [show j = (0 : Fin 1) from Fin.ext (by change j.val = 0; omega)]
    exact e x
  rw [alt_first,rest_add,rest_rest,rest_rest,E 0 (inside S) (by intro X x; rfl),
    E 1 (Map.zero _ _) (by intro X x; rfl)]
  rfl

theorem single_climb (g : Reduced x) : rest (single S) (alt (climb x)) = flow x := by
  rw [single_alt,climb,(g.rise.rest (part S 0 0)).zero_map,add_zero]; rfl

theorem diff_climb (e : diff x = 0) : diff (climb x) = rest (dest S 0) x := by
  rw [climb,← rest_diff,diff_rise e]; rfl

theorem alt_dest (x : Op S) : alt (rest (dest S 0) x) = 0 := by
  rw [alt_first,rest_rest,rest_rest,rev_sum]
  exact congrArg (fun t => rest t x)
    (Map.ext fun z => (dest_face z 0).trans (dest_face z 1).symm)

theorem normal_offset (h : Reduced y) : Normal (rest (offset a 0) y) := by
  intro i hi X z _ e
  have hz : (offset a 0).app z = (L S).pt := by
    apply Subtype.ext
    change bin a.onP.sub (z.1 (Fin.last 0).castSucc) (z.1 (Fin.last 1)) = (P S).pt
    have q : i = 0 := by omega
    subst i
    change z.1 (Fin.last 0).castSucc = z.1 (Fin.last 1) at e
    rw [e,a.onP.self]
  rw [eval_rest,hz,h]

structure Lift (r : ℕ) (x : Op S) (y : Op (L S)) (v : Op (nerve S 1)) : Prop where
  dim : Degree r v
  norm : Normal v
  bind : diff v = alt (climb x)
  low : rest (single S) v = y

theorem Lift.add (h : Lift r x y v) (g : Lift r x' y' v') :
    Lift r (x+x') (y+y') (v+v') := by
  refine ⟨h.dim.add g.dim,h.norm.add g.norm,?_,by rw [rest_add,h.low,g.low]⟩
  rw [diff_add,h.bind,g.bind]; simp only [climb,rise_add,rest_add,alt_add]

theorem offset_lift (h : Cycle r y) : Lift r 0 y (rest (offset a 0) y) :=
  ⟨h.dim.rest _,normal_offset a h.red,
    by rw [← rest_diff,h.closed,rest_zero,climb,rise_zero,rest_zero,alt_zero],
    by rw [rest_rest,single_offset,rest_id]⟩

include a f in
theorem lift_pair (h : Cycle (r+2) x) (g : Degree r y) (b : Reduced y)
    (e : flow x = diff y) : ∃ v, Lift r x y v := by
  have gz : Normal (alt (climb x)) := Normal.alt (by intro i hi; omega)
  have hz : Cycle (r+1) (alt (climb x)) :=
    ⟨dim_alt (h.dim.rise.rest _),gz.red (by decide),by
      rw [← alt_diff,diff_climb h.closed,alt_dest]⟩
  have j := single_detect a f hz (by rw [single_climb h.red,e,cls_diff])
  obtain ⟨u,hu,gu,eu⟩ := normal_primitive (by decide) hz.dim gz j
  have hu' := hu.deg rfl
  have t : Cycle r (rest (single S) u + y) :=
    ⟨(hu'.rest _).add g,((gu.red (by decide)).rest _).add b,by
      rw [diff_add,← rest_diff,eu,single_climb h.red,e,cancel]⟩
  have q := offset_lift a t
  exact ⟨_,hu'.add q.dim,gu.add q.norm,
    by rw [diff_add,eu,q.bind]; simp only [climb,rise_zero,rest_zero,alt_zero,add_zero],
    by rw [rest_add,q.low,← add_assoc,cancel,zero_add]⟩

end Cech

end Barratt.Sym

end

/-! A zero tensor obstruction gives a primitive on the mapping cone. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Cech
variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r : ℕ}

variable {x : Op S} {y : Op (L S)} {v : Op (nerve S 1)}
variable (a : Law S) (f : FiniteType (L S)) (c : Starts (L S) d) (s : Onto S)

theorem acyclic_first {z : Op (nerve S 0)} (e : diff z = 0) : cls z = 0 := by
  have E : (part S 0 0).then (diag S 0) = ident _ := by
    apply Map.ext
    intro X x
    apply Subtype.ext
    funext j
    exact congrArg x.1 (show 0 = j from Fin.ext (by change 0 = j.val; omega))
  have g : cls (rest (diag S 0) z) = 0 := P.acyclic (by rw [← rest_diff,e,rest_zero])
  have t := congrArg (res (part S 0 0)) g
  rwa [res_cls,rest_rest,E,rest_id,map_zero] at t

theorem alt_split (t : Op (nerve S 0)) : alt (splitBase t) = alt t := by
  rw [splitBase,alt_add,alt_first (rest (Map.zero (nerve S 0) _) t),rest_rest,rest_rest]
  change alt t + (rest (Map.zero (nerve S 1) _) t + rest (Map.zero (nerve S 1) _) t) = _
  rw [cancel,add_zero]

theorem homotopy_climb (x : Op S) : diff (climb x) + climb (diff x) = rest (dest S 0) x := by
  rw [climb,climb,← rest_diff,← rest_add,homotopy_rise]; rfl

theorem Lift.cycle (h : Lift r x y v) : Cycle r (alt v) :=
  ⟨dim_alt h.dim,h.norm.alt.red (by decide),by rw [← alt_diff,h.bind,alt_alt]⟩

def obstruction (a : Law S) (v : Op (nerve S 1)) := cls (rest (double a) (alt v))

theorem obstruction_add (v w : Op (nerve S 1)) :
    obstruction a (v+w) = obstruction a v + obstruction a w := by
  simp only [obstruction,alt_add,rest_add,map_add]

include f c s in
theorem inject (h : Cycle (r+2) x) (t : Lift r x y v) (l : r < 3*d)
    (e : obstruction a v = 0) :
    ∃ b, Degree (r+1) b ∧ Reduced b ∧ diff b = x ∧ cls y = cls (flow b) := by
  have j := double_detect a f t.cycle e
  obtain ⟨u,hu,_,eu,zu⟩ := remove_column a f c s t.dim t.norm j l
  let w := splitBase u
  have hw : Degree r w := hu.add (hu.rest _)
  have ew : diff (alt w) = alt (climb x) := by
    rw [alt_split,eu,t.bind]
  have g : alt (diff w + climb x) = 0 := by rw [alt_add,alt_diff,ew,cancel]
  obtain ⟨b,hb,eb⟩ := augment s (hw.diff.add (h.dim.rise.rest _)) g
  change rest (dest S 0) b = diff w + climb x at eb
  have db : diff b = x := by
    apply dest_injective (n := 0) s
    rw [rest_diff,eb,diff_add,diff_diff,diff_climb h.closed,zero_add]
  have rb : Reduced b := by
    have rb' : Reduced (rest (dest S 0) b) := by
      rw [eb]; exact (split_red u).diff.add (h.red.rise.rest _)
    intro X
    have rb'' := rb' (X := X)
    rwa [eval_rest,Map.base] at rb''
  have cw : cls w = cls (climb b) := by
    apply rev_add.mp
    rw [← map_add]
    apply acyclic_first
    have e' := homotopy_climb b
    rw [db,eb] at e'
    rw [diff_add,add_right_cancel e',cancel]
  refine ⟨b,hb,rb,db,?_⟩
  have zw : cls (alt w) = cls v := by rw [alt_split,zu]
  have zw' : cls (alt w) = cls (alt (climb b)) := by
    simp only [alt_first,map_add,← res_cls,cw]
  rw [← t.low,← res_cls,← zw,zw',res_cls,single_climb rb]

include a f c s in
theorem low_exact (h : Cycle (r+2) x) (g : Degree r y) (b : Reduced y)
    (e : flow x = diff y) (l : r < 2*d) :
    ∃ w, Degree (r+1) w ∧ Reduced w ∧ diff w = x ∧ cls y = cls (flow w) := by
  obtain ⟨v,hv⟩ := lift_pair a f h g b e
  have z := below a f c hv.cycle hv.norm.alt l
  exact inject a f c s h hv (by omega) (by rw [obstruction,← res_cls,z,map_zero])

end Cech

end Barratt.Sym

end
