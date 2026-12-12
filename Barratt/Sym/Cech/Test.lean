import Barratt.Sym.SplitRow

/-! Connectivity for normalized cochains, one path at a time. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Cech
variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r : ℕ}

variable (a : Law S) (f : FiniteType (L S)) (c : Starts (L S) d)

theorem split_detect {u : Op (nerve S (n+1))}
    (e : cls (rest (extend a n) u) = 0) : cls u = 0 := by
  have z := congrArg (res (splitRow a n)) e
  rwa [res_cls,rest_rest,split_extend,rest_id,map_zero] at z

theorem extend_other {u : Op (nerve S (n+1))} (hn : 0 < n) (g : Normal u) :
    rest (other _ _) (rest (extend a n) u) = 0 := by
  have e := extend_erase a g hn
  exact congrArg (rest (other (nerve S n) (L S))) e

theorem pack_along {ι : Type} [Fintype ι] (b : Table U ι k) (t : Map S T) (v : ι → Op T) :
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
    · obtain ⟨v,hv,_,ev⟩ := b.expand (clean_L S) (le_refl r) hc ga
      rw [ev,Table.pack,map_sum]
      apply Finset.sum_eq_zero
      intro i _
      simp only [hn,zero_add,one_mul] at l
      have p := b.weight c i
      rw [(hv i).to_zero (by omega),zero_cross,map_zero]
    have hn' : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨v,hv,gv,rv,ev⟩ := b.mixed (clean_L S) (le_refl r) hc ga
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
      exact Table.independent (clean S n) (clean_L S) (le_refl r)
        (fun p => (hv p).rest (erase S n t))
        (fun p => by rw [← rest_diff,gv,rest_zero]) he i
    obtain ⟨w,hw,gw,ew,zw⟩ := normalize hv' (gv i) erased
    rw [← zw]
    have hw' : Cycle j w := ⟨hw,gw.red hn',ew⟩
    have ge := b.weight c i
    rw [Nat.succ_mul] at l
    exact ih hw' gw (by omega)

theorem prod_detect {u : Op (prod (P S) T)} (ft : FiniteType T) (ct : Table.Clean T)
    (h : Cycle r u) (e : cls (rest (other _ _) u) = 0) : cls u = 0 := by
  obtain ⟨ι,_,⟨b⟩⟩ := ft.table r
  let v := rest (left (P S) T) (rest (axis (P S) T) u)
  have hv := (h.rest (axis _ _)).rest (left _ T)
  have z : cls v = 0 := by
    unfold v; rw [← res_cls,P.acyclic (h.rest (axis _ _)).closed,map_zero]
  have z' : cls (u+v) = 0 := by
    apply b.mixed_lower (clean_P S) ct (p := r+1) (q := 0)
      (fun {_ _} _ y => P.acyclic y.closed) (fun {_ _} hi => (Nat.not_lt_zero _ hi).elim)
      (le_refl r) (by omega) (h.add hv)
    · rw [rest_add]; exact cancel _
    · rw [rest_add,map_add,e,← res_cls,z,map_zero,zero_add]
  rwa [map_add,z,add_zero] at z'

end Cech

end Barratt.Sym

end

/-! Eliminating normalized terms beyond the first two columns, by induction
on the vertical degree. The bound is strict at the cubic term. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Cech
variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r : ℕ}

variable (a : Law S) (f : FiniteType (L S)) (c : Starts (L S) d) (s : Onto S)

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

include a f c s in
theorem remove_column {u : Op (nerve S (n+1))} (h : Degree r u)
    (g : Normal u) (z : cls (alt u) = 0) (l : r < (n+3)*d) :
    ∃ t, Degree r t ∧ Normal t ∧ diff (alt t) = diff u ∧ cls (alt t) = cls u := by
  obtain ⟨v,hv,gv,ev,bv⟩ := joint_primitive a f c s (Nat.succ_pos _) (dim_alt h) g.alt
    (alt_alt u) z l
  obtain ⟨w,hw,gw,ew⟩ := horizontal_grade s hv gv bv
  obtain ⟨t,ht,gt,et⟩ := horizontal s (h.add (hw.diff.deg rfl)) (g.add gw.diff)
    (by rw [alt_add,alt_diff,ew,ev,cancel])
  exact ⟨t,ht,gt,by rw [et,diff_add,diff_diff,add_zero],by rw [et,map_add,cls_diff,add_zero]⟩

end Cech

end Barratt.Sym

end

/-! Testing normalized terms on one and two copies of the loop object. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Cech
variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r : ℕ}

variable (a : Law S) (f : FiniteType (L S))

def single (S : Obj) : Map (L S) (nerve S 1) where
  app x := ⟨fun i => if i = 0 then (P S).pt else x.1,by
    intro i j
    dsimp only
    split_ifs <;> simp only [Map.base,x.2]⟩
  base := by intro X; apply Subtype.ext; funext i; change (if i = 0 then (P S).pt else (P S).pt) = _; split <;> rfl
  natural g x := by
    apply Subtype.ext
    funext j
    change (if j = 0 then (P S).pt else (P S).res g x.1) =
      (P S).res g (if j = 0 then (P S).pt else x.1)
    split <;> simp

def firstTwo (a : Law S) : Map (prod (P S) (L S)) (nerve S 1) :=
  (along (diag S 0) _).then (extend a 0)

theorem firstTwo_pt : (other _ _).then (firstTwo a) = single S := by
  apply Map.ext
  intro X x
  apply Subtype.ext
  funext j
  change values a ((diag S 0).app (P S).pt) x j = if j = 0 then (P S).pt else x.1
  have E : j = 0 ∨ j = 1 := by
    have q : j.val = 0 ∨ j.val = 1 := by omega
    exact q.imp (fun e => Fin.ext e) (fun e => Fin.ext e)
  rcases E with rfl|rfl
  · exact values_cast _ _ _ (0 : Fin 1)
  · exact (values_last _ _ _).trans (a.onP.unitL x.1)

def firstBack (a : Law S) := (splitRow a 0).then (along (part S 0 0) (L S))

theorem first_id : (firstBack a).then (firstTwo a) = ident _ := by
  have eq : (along (part S 0 0) (L S)).then (along (diag S 0) _) = ident _ := by
    apply Map.ext
    intro X x
    refine Prod.ext (Subtype.ext ?_) rfl
    funext i
    exact congrArg x.1.1 (show 0 = i by omega)
  change (splitRow a 0).then (((along (part S 0 0) (L S)).then (along (diag S 0) _)).then
    (extend a 0)) = _
  rw [eq]; exact split_extend a 0

def double (a : Law S) : Map (prod (L S) (L S)) (nerve S 2) :=
  (along (single S) (L S)).then (extend a 1)

def flatten (S T U : Obj) : Map (prod S (prod T U)) (prod (prod S T) U) :=
  ((left S _).pair ((right S _).then (left T U))).pair ((right S _).then (right T U))

def nest (S T U : Obj) : Map (prod (prod S T) U) (prod S (prod T U)) :=
  ((left _ U).then (left S T)).pair (((left _ U).then (right S T)).pair (right _ U))

def firstThree (a : Law S) : Map (prod (P S) (prod (L S) (L S))) (nerve S 2) :=
  (flatten _ _ _).then ((along (firstTwo a) _).then (extend a 1))

theorem firstThree_pt : (other _ _).then (firstThree a) = double a := by
  change (along ((other _ _).then (firstTwo a)) (L S)).then (extend a 1) = _
  rw [firstTwo_pt]; rfl

theorem single_offset : (single S).then (offset a 0) = ident _ := by
  rw [← firstTwo_pt a]
  change ((other _ _).then (along (diag S 0) (L S))).then
    ((extend a 0).then (offset a 0)) = _
  rw [extend_offset]; rfl

include a f in
theorem single_detect {u : Op (nerve S 1)} (h : Cycle r u)
    (e : cls (rest (single S) u) = 0) : cls u = 0 := by
  have z := prod_detect f (clean_L S) (h.rest (firstTwo a))
    (by rw [rest_rest,firstTwo_pt,e])
  have t := congrArg (res (firstBack a)) z
  rwa [res_cls,rest_rest,first_id,rest_id,map_zero] at t

include f in
theorem double_detect {u : Op (nerve S 2)} (h : Cycle r u)
    (e : cls (rest (double a) u) = 0) : cls u = 0 := by
  have z := prod_detect (f.prod f) ((clean_L S).prod (clean_L S)) (h.rest (firstThree a))
    (by rw [rest_rest,firstThree_pt,e])
  have t := congrArg (res ((along (firstBack a) (L S)).then (nest _ _ _))) z
  rw [res_cls,rest_rest,map_zero] at t
  change cls (rest ((along ((firstBack a).then (firstTwo a)) (L S)).then (extend a 1)) u)
    = 0 at t
  rw [first_id] at t
  exact split_detect a t

end Cech

end Barratt.Sym

end
