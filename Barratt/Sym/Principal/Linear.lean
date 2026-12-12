import Barratt.Sym.Principal.Normalize

/-! Splitting off the last entry using a principal action. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Principal
variable {S : Principal} {T U V : Obj} {X Y Z : Type} {n m i j k d r : ℕ}

structure Action (S : Principal) where
  translate : Map (prod S.total S.fiber) S.total
  over : ∀ ⦃X : Type⦄ (x : S.total.el X) (y : S.fiber.el X),
    S.proj.app (translate.app (x,y)) = S.proj.app x
  unit : ∀ ⦃X : Type⦄ (x : S.total.el X), translate.app (x,S.fiber.pt) = x
  offset : ∀ ⦃X : Type⦄ (x y : S.total.el X), S.proj.app x = S.proj.app y → S.fiber.el X
  diagonal : ∀ ⦃X : Type⦄, offset (S.total.pt (X := X)) S.total.pt rfl = S.fiber.pt
  natural : ∀ {X Y : Type} (f : X → Y) (x y : S.total.el Y) (e : S.proj.app x = S.proj.app y),
    offset (S.total.res f x) (S.total.res f y) (by rw [Map.natural,Map.natural,e]) =
      S.fiber.res f (offset x y e)
  redo : ∀ ⦃X : Type⦄ (x y : S.total.el X) (e : S.proj.app x = S.proj.app y),
    translate.app (x,offset x y e) = y

variable (a : Action S)

def values (a : Action S) (x : (nerve S n).el X) (y : S.fiber.el X) :
    Fin (n+2) → S.total.el X :=
  Fin.lastCases (motive := fun _ => S.total.el X)
    (a.translate.app (x.1 (Fin.last n),y)) x.1

theorem values_last (x : (nerve S n).el X) (y : S.fiber.el X) :
    values a x y (Fin.last (n+1)) = a.translate.app (x.1 (Fin.last n),y) :=
  Fin.lastCases_last

theorem values_cast (x : (nerve S n).el X) (y : S.fiber.el X) (j : Fin (n+1)) :
    values a x y j.castSucc = x.1 j := Fin.lastCases_castSucc _

theorem values_end (x : (nerve S n).el X) (y : S.fiber.el X) (i : Fin (n+2)) :
    S.proj.app (values a x y i) = S.proj.app (x.1 (Fin.last n)) := by
  induction i using Fin.lastCases with
  | last => rw [values_last,a.over]
  | cast j => rw [values_cast,x.2 j _]

def extend (a : Action S) (n : ℕ) : Map (prod (nerve S n) S.fiber) (nerve S (n+1)) where
  app x := ⟨values a x.1 x.2,fun i j =>
    (values_end a x.1 x.2 i).trans (values_end a x.1 x.2 j).symm⟩
  base := by
    intro X
    apply Subtype.ext
    funext j
    change values a (nerve S n).pt S.fiber.pt j = S.total.pt
    induction j using Fin.lastCases with
    | last => rw [values_last]; exact a.translate.base
    | cast => rw [values_cast]; rfl
  natural g x := by
    apply Subtype.ext
    funext j
    change values a ((nerve S n).res g x.1) (S.fiber.res g x.2) j =
      S.total.res g (values a x.1 x.2 j)
    induction j using Fin.lastCases with
    | last => rw [values_last,values_last]; exact a.translate.natural g (x.1.1 (Fin.last n),x.2)
    | cast => rw [values_cast,values_cast]; rfl

def truncate (S : Principal) (n : ℕ) : Map (nerve S (n+1)) (nerve S n) := reorder S Fin.castSucc

def offset (a : Action S) (n : ℕ) : Map (nerve S (n+1)) S.fiber where
  app x := a.offset (x.1 (Fin.last n).castSucc) (x.1 (Fin.last (n+1))) (x.2 _ _)
  base := by intro X; exact a.diagonal (X := X)
  natural g x := a.natural g _ _ _

def splitRow (a : Action S) (n : ℕ) := (truncate S n).pair (offset a n)

theorem split_extend (n : ℕ) : (splitRow a n).then (extend a n) = ident _ := by
  apply Map.ext
  intro X x
  apply Subtype.ext
  funext j
  change values a ((truncate S n).app x) ((offset a n).app x) j = x.1 j
  induction j using Fin.lastCases with
  | last => rw [values_last]; exact a.redo _ _ (x.2 (Fin.last n).castSucc (Fin.last (n+1)))
  | cast => rw [values_cast]; rfl

variable {u : Op (nerve S (n+1))}

theorem extend_axis (g : Normal u) :
    rest (axis _ _) (rest (extend a n) u) = 0 := by
  apply op_ext
  intro X x
  rw [eval_rest,eval_rest,eval_zero]
  apply g n (by omega) _ (by omega)
  change values a x S.fiber.pt (Fin.last n).castSucc = values a x S.fiber.pt (Fin.last (n+1))
  rw [values_cast,values_last]; exact (a.unit _).symm

def along {S : Obj} (f : Map S T) (U : Obj) : Map (prod S U) (prod T U) :=
  ((left S U).then f).pair (right S U)

theorem along_cross {S : Obj} (f : Map S T) (v : Op T) (w : Op U) :
    rest (along f U) (cross v w) = cross (rest f v) w := by
  rw [cross,rest_mult]; rfl

theorem extend_erase (g : Normal u) (e : i < n) :
    rest (along (erase S n i) S.fiber) (rest (extend a n) u) = 0 := by
  apply op_ext
  intro X x
  rw [eval_rest,eval_rest,eval_zero]
  apply g i (by omega) _ (by omega)
  let y := (erase S n i).app x.1
  change values a y x.2 (Fin.castSucc ⟨i,by omega⟩) =
    values a y x.2 (Fin.castSucc ⟨i+1,by omega⟩)
  rw [values_cast,values_cast]
  change x.1.1 (repeatAt n i _) = x.1.1 (repeatAt n i _)
  apply congrArg x.1.1; apply Fin.ext; simp [repeatAt]

end Principal

end Barratt.Sym

end

/-! Connectivity for normalized cochains, one coordinate at a time. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Principal
variable {S : Principal} {T U V : Obj} {X Y Z : Type} {n m i j k d r : ℕ}

variable (a : Action S) (f : FiniteType S.fiber) (c : Starts S.fiber d)

theorem split_detect {u : Op (nerve S (n+1))}
    (e : cls (rest (extend a n) u) = 0) : cls u = 0 := by
  have z := congrArg (res (splitRow a n)) e
  rwa [res_cls,rest_rest,split_extend,rest_id,map_zero] at z

theorem extend_other {u : Op (nerve S (n+1))} (hn : 0 < n) (g : Normal u) :
    rest (other _ _) (rest (extend a n) u) = 0 := by
  have e := extend_erase a g hn
  exact congrArg (rest (other (nerve S n) S.fiber)) e

theorem pack_along {S : Obj} {ι : Type} [Fintype ι] (b : Table U ι k) (t : Map S T) (v : ι → Op T) :
    b.pack (fun j => rest t (v j)) = rest (along t U) (b.pack v) := by
  simp only [Table.pack,rest_sum,along_cross]

include a f c in
theorem below {u : Op (nerve S n)} (h : Cycle r u) (g : Normal u) (l : r < n*d) :
    cls u = 0 := by
  induction n generalizing r with
  | zero => simp at l
  | succ n ih =>
    obtain ⟨ι,_,⟨b⟩⟩ := f.table r
    have hc := h.rest (extend a n)
    have ga := extend_axis a g
    apply split_detect a
    by_cases hn : n = 0
    · obtain ⟨v,hv,_,ev⟩ := b.expand (S.cleanFiber) (le_refl r) hc ga
      rw [ev,Table.pack,map_sum]
      apply Finset.sum_eq_zero
      intro i _
      simp only [hn,zero_add,one_mul] at l
      have p := b.weight c i
      rw [(hv i).to_zero (by omega),zero_cross,map_zero]
    have hn' : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨v,hv,gv,rv,ev⟩ := b.mixed (S.cleanFiber) (le_refl r) hc ga
      (by rw [extend_other a hn' g,map_zero])
    rw [ev,Table.pack,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rcases (hv i).cases with hx|⟨j,hj,hv'⟩
    · rw [hx,zero_cross,map_zero]
    apply Table.cross_boundary (clean S n) (show Cycle j (v i) from ⟨hv',rv i,gv i⟩) (b.cycle i)
    have erased : ∀ t < n, cls (rest (erase S n t) (v i)) = 0 := by
      intro t ht
      have he : cls (b.pack (fun p => rest (erase S n t) (v p))) = 0 := by
        rw [pack_along,← res_cls,← ev,res_cls,extend_erase a g ht,map_zero]
      exact Table.independent (clean S n) (S.cleanFiber) (le_refl r)
        (fun p => (hv p).rest (erase S n t))
        (fun p => by rw [← rest_diff,gv,rest_zero]) he i
    obtain ⟨w,hw,gw,ew,zw⟩ := normalize hv' (gv i) erased
    rw [← zw]
    have hw' : Cycle j w := ⟨hw,gw.red hn',ew⟩
    have ge := b.weight c i
    rw [Nat.succ_mul] at l
    exact ih hw' gw (by omega)

end Principal

end Barratt.Sym

end

/-! Eliminating normalized terms beyond the first two columns, by induction
on the vertical degree. The bound is strict at the cubic term. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Principal
variable {S : Principal} {T U V : Obj} {X Y Z : Type} {n m i j k d r : ℕ}

variable (a : Action S) (f : FiniteType S.fiber) (c : Starts S.fiber d) (s : Onto S)

include s in
theorem horizontal_grade {u : Op (nerve S (n+1))} (h : Grade r 0 u)
    (g : Normal u) (e : alt u = 0) : ∃ v, Grade r 0 v ∧ Normal v ∧ alt v = u := by
  rcases h.cases with rfl|⟨j,hj,h⟩
  · exact ⟨0,Grade.zero _ _ _,by intro _ _ _ _ _ _; rfl,alt_zero⟩
  obtain ⟨v,hv,gv,ev⟩ := horizontal s h g e
  exact ⟨v,hv.grade hj,gv,ev⟩

include a f c s in
theorem joint_primitive {u : Op (nerve S n)} (hn : 0 < n) (h : Degree r u)
    (g : Normal u) (e : alt u = 0) (z : cls u = 0) (l : r < (n+1)*d) :
    ∃ v, Grade r 0 v ∧ Normal v ∧ diff v = u ∧ alt v = 0 := by
  induction r generalizing n with
  | zero =>
    obtain ⟨v,hv,gv,ev⟩ := normal_primitive hn h g z
    exact ⟨v,hv,gv,ev,by rw [hv.to_zero (by omega),alt_zero]⟩
  | succ r ih =>
    obtain ⟨v,hv,gv,ev⟩ := normal_primitive hn h g z
    have H := dim_alt (hv.deg rfl)
    have G := gv.alt
    have z' : cls (alt v) = 0 := below a f c
      (show Cycle r (alt v) from
        ⟨H,G.red (Nat.succ_pos _),by rw [← alt_diff,ev,e]⟩) G (by omega)
    obtain ⟨w,hw,gw,ew,bw⟩ := ih (Nat.succ_pos n) H G (alt_alt v) z' (by
      rw [Nat.succ_mul (n+1)]; omega)
    obtain ⟨t,ht,gt,et⟩ := horizontal_grade s hw gw bw
    exact ⟨v+diff t,hv.add ht.diff,gv.add gt.diff,by rw [diff_add,ev,diff_diff,add_zero],
      by rw [alt_add,alt_diff,et,ew,cancel]⟩

end Principal

end Barratt.Sym

end

/-! A primitive on the total space descends modulo a coboundary
when its difference on the double fiber product is exact. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Principal
variable {S : Principal} {T U V : Obj} {X Y Z : Type} {n m i j k d r : ℕ}

variable (a : Action S) (f : FiniteType S.fiber) (c : Starts S.fiber d) (s : Onto S)
variable {x : Op S.base} {y : Op S.total}

theorem alt_first (z : Op (nerve S 0)) :
    alt z = rest (face S 0 0) z + rest (face S 0 1) z := by
  simp only [alt,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add]

theorem alt_split (t : Op (nerve S 0)) : alt (splitBase t) = alt t := by
  rw [splitBase,alt_add,alt_first (rest (Map.zero (nerve S 0) _) t),rest_rest,rest_rest]
  change alt t + (rest (Map.zero (nerve S 1) _) t + rest (Map.zero (nerve S 1) _) t) = _
  rw [cancel,add_zero]

theorem alt_dest (x : Op S.base) : alt (rest (dest S 0) x) = 0 := by
  rw [alt_first,rest_rest,rest_rest,rev_sum]
  exact congrArg (fun t => rest t x)
    (Map.ext fun z => (dest_face z 0).trans (dest_face z 1).symm)

include a f c s in
theorem descend (h : Degree r y) (b : Reduced y)
    (e : diff y = rest S.proj x)
    (z : cls (alt (rest (part S 0 0) y)) = 0) (l : r < 2*d) :
    ∃ t, Degree r t ∧ Reduced t ∧ diff t = x ∧ cls y = cls (rest S.proj t) := by
  let w := rest (part S 0 0) y
  have hw : Degree r w := h.rest _
  have g : Normal w := fun i hi => (Nat.not_lt_zero i hi).elim
  obtain ⟨v,hv,gv,ev,bv⟩ := joint_primitive a f c s (by decide : 0 < 1)
    (dim_alt hw) g.alt (alt_alt w) z l
  obtain ⟨t,ht,_,et⟩ := horizontal_grade s hv gv bv
  have ht' : Grade r 0 (splitBase t) := ht.add (ht.rest _)
  obtain ⟨u,hu,eu⟩ := augment s (hw.add (ht'.diff.deg rfl))
    (by rw [alt_add,alt_diff,alt_split,et,ev,cancel])
  have D : rest S.proj u = y + rest (diag S 0) (diff (splitBase t)) := by
    have H := congrArg (rest (diag S 0)) eu
    rw [rest_add] at H
    exact H
  refine ⟨u,hu,?_,dest_injective (n := 0) s ?_,?_⟩
  · have R : Reduced (rest S.proj u) := by rw [D]; exact b.add ((split_red _).diff.rest _)
    intro X
    have A := R (X := X)
    rwa [eval_rest,Map.base] at A
  · rw [rest_diff,eu,diff_add,diff_diff,add_zero]
    unfold w
    rw [← rest_diff,e]; rfl
  · rw [D,rest_diff,map_add,cls_diff,add_zero]

end Principal

end Barratt.Sym

end

/-! Connectivity and descent from the restriction to a single fiber.
The bound is strict at the first possible product. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Principal
variable {S : Principal} {T U V : Obj} {X Y Z : Type} {n m i j k d r : ℕ}

variable (a : Action S) (f : FiniteType S.fiber) (c : Starts S.fiber d) (s : Onto S)
variable {x : Op S.base} {y : Op S.total}

def Action.inc (a : Action S) : Map S.fiber S.total :=
  (other S.total S.fiber).then a.translate

theorem Action.inc_proj (a : Action S) : a.inc.then S.proj = Map.zero _ _ :=
  Map.ext (fun x => (a.over S.total.pt x).trans S.proj.base)

theorem normal_first (z : Op (nerve S 0)) : Normal (alt z) :=
  Normal.alt (fun i hi => (Nat.not_lt_zero i hi).elim)

theorem first_cycle (h : Degree r y) (e : diff y = rest S.proj x) :
    Cycle r (alt (rest (part S 0 0) y)) := by
  refine ⟨dim_alt (h.rest _),(normal_first _).red (by decide),?_⟩
  rw [← alt_diff,← rest_diff,e]; exact alt_dest _

include a f c s in
theorem starts (b : Starts S.base d) : Starts S.total d := by
  intro i y l h
  have E : diff y = rest S.proj 0 := h.closed
  have Z := below a f c (first_cycle h.dim E) (normal_first _) (by omega)
  obtain ⟨t,ht,rt,et,qt⟩ := descend a f c s h.dim h.red E Z (by omega)
  rw [qt,← res_cls,b l ⟨ht,rt,et⟩,map_zero]

theorem starts_nerve (h : Starts S.total d) : Starts (nerve S 0) d := by
  intro i u l g
  have E : (part S 0 0).then (diag S 0) = ident _ := by
    apply Map.ext
    intro X x
    apply Subtype.ext
    funext j
    exact congrArg x.1 (show 0 = j from Fin.ext (by change 0 = j.val; omega))
  have H := congrArg (res (part S 0 0)) (h l (g.rest (diag S 0)))
  rwa [res_cls,rest_rest,E,rest_id,map_zero] at H

theorem test_other (b : Reduced y) :
    rest (other _ _) (rest (extend a 0) (alt (rest (part S 0 0) y))) =
      rest a.inc y := by
  rw [alt_first,rest_add,rest_add]
  have E : ((other _ _).then (extend a 0)).then ((face S 0 0).then (part S 0 0)) = a.inc := by
    apply Map.ext
    intro X x
    change values a (nerve S 0).pt x (Fin.last 1) = _
    rw [values_last]; rfl
  have F : ((other _ _).then (extend a 0)).then ((face S 0 1).then (part S 0 0)) =
      Map.zero _ _ := by
    apply Map.ext
    intro X x
    change values a (nerve S 0).pt x (Fin.castSucc 0) = _
    rw [values_cast]; rfl
  rw [rest_rest,rest_rest,rest_rest,rest_rest,rest_rest,rest_rest]
  change rest (((other _ _).then (extend a 0)).then ((face S 0 0).then (part S 0 0))) y +
    rest (((other _ _).then (extend a 0)).then ((face S 0 1).then (part S 0 0))) y = _
  rw [E,F,b.zero_map,add_zero]

include f c s in
theorem linear (b : Starts S.base d) (h : Degree r y) (g : Reduced y)
    (e : diff y = rest S.proj x) (t : cls (rest a.inc y) = 0) (l : r < 2*d) :
    ∃ z, Degree r z ∧ Reduced z ∧ diff z = x ∧ cls y = cls (rest S.proj z) := by
  apply descend a f c s h g e _ l
  obtain ⟨ι,_,⟨B⟩⟩ := f.table r
  apply split_detect a
  exact B.mixed_lower (clean S 0) S.cleanFiber (starts_nerve (starts a f c s b)) c
    le_rfl (by omega) ((first_cycle h e).rest _) (extend_axis a (normal_first _))
    (by rw [test_other a g,t])

end Principal

end Barratt.Sym

end
