import Barratt.Sym.Table

/-! Naturality and evaluation on standard simplices for the two
components of the multiplication cone. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Table
variable {S T U : Obj} {X Y ι : Type} [Fintype ι] {n m k : ℕ}
variable (b : Table T ι m)

variable {b} {z y : Panel S T ι}

def change (f : Raw U S) (z : Panel S T ι) : Panel U T ι :=
  ((f.along T).pre z.1,fun a => f.pre (z.2 a))
omit [Fintype ι] in
theorem change_add (f : Raw U S) (z y : Panel S T ι) :
    change f (z+y) = change f z + change f y := rfl
omit [Fintype ι] in
@[simp] theorem change_zero (f : Raw U S) : change f (0 : Panel S T ι) = 0 := rfl

theorem Fits.change (h : b.Fits n z) (f : Raw U S) : b.Fits n (Table.change f z) :=
  ⟨h.fst.pre _,fun a => (h.snd a).pre _,show f.pre (rest (Sym.axis S T) z.1) = 0 by rw [h.axis,f.pre_zero]⟩

theorem change_step (f : Raw U S) (b : Table T ι m) (z : Panel S T ι) :
    change f (b.step z) = b.step (change f z) := by
  apply Prod.ext
  · simp only [change,step,Raw.pre_add,Raw.pre_diff,pack,Raw.pre_sum,cross_pre]
  · exact funext fun _ => f.pre_diff _

omit [Fintype ι] in
theorem change_label (f : Raw U S) (a : X) (x : U.el X) (z : Panel S T ι) :
    change (label a x) (change f z) = change (label a (f.app x)) z := by
  apply Prod.ext
  · funext n y
    exact congrArg (z.1 n) (Prod.ext (f.natural y.1 x) rfl)
  · funext i n y
    exact congrArg (z.2 i n) (f.natural y x)

theorem Fits.detect (h : b.Fits n z) (g : b.Fits n y)
    (e : ∀ {j : ℕ} (a : Fin j) (x : S.el (Fin j)),
      Table.change (label a x) z = Table.change (label a x) y) : z = y := by
  apply Prod.ext
  · funext j x
    cases j with
    | zero => rw [h.fst 0 (Or.inl rfl),g.fst 0 (Or.inl rfl)]
    | succ j =>
      have t := congrArg (fun r => r.1 (j+1) (id,x.2)) (e 0 x.1)
      change z.1 (j+1) ((label 0 x.1).app id,x.2) = y.1 (j+1) ((label 0 x.1).app id,x.2) at t
      rwa [label_id] at t
  · funext i j x
    cases j with
    | zero => rw [h.snd i 0 (Or.inl rfl),g.snd i 0 (Or.inl rfl)]
    | succ j =>
      have t := congrArg (fun r => r.2 i (j+1) id) (e 0 x)
      change z.2 i (j+1) ((label 0 x).app id) = y.2 i (j+1) ((label 0 x).app id) at t
      rwa [label_id] at t

def space (b : Table T ι m) (S : Obj) (n : ℕ) : Submodule F₂ (Panel S T ι) where
  carrier := {z | b.Fits n z}
  zero_mem' := Fits.zero _ _ _
  add_mem' := Fits.add
  smul_mem' := by
    intro c z hz
    rcases binary c with rfl|rfl
    · rw [zero_smul]; exact Fits.zero _ _ _
    · rwa [one_smul]

omit [Fintype ι] in
theorem panel_cancel (z : Panel S T ι) : z+z = 0 :=
  Prod.ext (cancel _) (funext fun _ => cancel _)
omit [Fintype ι] in
theorem panel_rev (z y : Panel S T ι) : z+y = 0 ↔ z = y := by
  constructor
  · intro h; exact add_right_cancel (h.trans (panel_cancel y).symm)
  · rintro rfl; exact panel_cancel _

end Table

end Barratt.Sym

end

/-! Exactness on the representing simplices, first for linear
independence and then for spanning. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Table
variable {S T U : Obj} {X Y ι : Type} [Fintype ι] {n m k : ℕ}
variable (b : Table T ι m)

def units (S : Obj) (c : ι → F₂) (a : ι) := constOp S (c a)

theorem pack_units (S : Obj) (c : ι → F₂) :
    b.pack (units S c) = rest (right S T) (∑ a, c a • b.cell a) := by
  rw [pack,rest_sum]
  exact Finset.sum_congr rfl fun a _ => cross_unit (b.cycle a).dim _ _

omit [Fintype ι] in
theorem units_grade {c : ι → F₂} {wt : ι → ℕ} (S : Obj)
    (h : ∀ a, n ≠ wt a → c a = 0) : ∀ a, Grade (n+1) (wt a) (units S c a) := by
  intro a
  by_cases e : n = wt a
  · exact (const_deg _ _).grade (by omega)
  rw [units,h _ e,show constOp S 0 = 0 by funext j x; simp [constOp]]
  exact Grade.zero _ _ _

theorem pack_indep {c : ι → F₂} (hc : ∀ a, n ≠ b.wt a → c a = 0)
    (v : Op (prod S T)) (eq : b.pack (units S c) = diff v) : ∀ a, c a = 0 := by
  rw [b.pack_units] at eq
  have g := congrArg (rest (other S T)) eq
  rw [rest_rest,rest_diff] at g
  apply b.indep _ hc
  change (∑ a, c a • b.cell a) = diff (rest (other S T) v) at g
  have e := congrArg cls g
  simpa only [map_sum,map_smul,cls_diff] using e

variable {b} {a : X}

theorem model_right {z : Panel (delta a) T ι} (h : b.Fits n z) (e : b.step z = 0) :
    ∃ w : ι → Op (delta a), (∀ i, Grade n (b.wt i) (w i)) ∧ ∀ i, diff (w i) = z.2 i := by
  have r : ∀ i, diff (z.2 i) = 0 := congrFun (congrArg Prod.snd e)
  have l : diff z.1 + b.pack z.2 = 0 := congrArg Prod.fst e
  choose w c hw hc he using fun i => simplex_primitive a (h.snd i) (r i)
  have t : z.2 = (fun i => diff (w i)) + units (delta a) c := funext he
  rw [t,b.pack_add,← b.pack_diff hw,← add_assoc,rev_sum,← diff_add] at l
  have g := b.pack_indep hc _ l.symm
  refine ⟨w,hw,fun i => ?_⟩
  rw [he i,g i,show constOp (delta a) 0 = 0 by funext j x; simp [constOp],add_zero]

theorem model_zero {z : Panel (delta a) T ι} (h : b.Fits 0 z) (e : b.step z = 0) :
    z = 0 := by
  obtain ⟨w,hw,he⟩ := model_right h e
  refine Prod.ext (h.fst.to_zero (by omega)) (funext fun i => ?_)
  rw [← he,(hw i).to_zero (Nat.zero_le _),diff_zero]; rfl

theorem red_other {u : Op (prod S T)} (h : rest (axis S T) u = 0) :
    Reduced (rest (other S T) u) := by
  intro Y
  rw [eval_rest,Map.base]
  have e := congrArg (fun v => eval v (S.pt (X := Y))) h
  rw [eval_rest,Map.base,eval_zero] at e
  exact e

def Clean (S : Obj) := ∀ x : S.el (Fin 0), x = S.pt

theorem red_primitive (hc : Clean S) {u : Op S} (h : Degree n u) (g : Reduced u) (e : cls u = 0) :
    ∃ w, Grade n 0 w ∧ Reduced w ∧ diff w = u := by
  cases n with
  | zero =>
    obtain ⟨v,hv⟩ := zero_cls.mp e
    have q : u = 0 := by
      rw [← g.splitBase,← hv,← diff_split]
      have h' : Degree 0 (diff (splitBase v)) := by rwa [diff_split,hv,g.splitBase]
      rw [← h'.piece,← diff_piece 0]
      have z : piece 0 (splitBase v) = 0 := by
        apply op_ext
        intro X x
        rw [eval_piece,eval_zero]
        funext l; cases l with
        | nil =>
          have e' : S.res (List.get ([] : List X)) x = S.pt := hc _
          simp [part,eval,e',splitBase,rest,Map.zero]; grind
        | cons => simp [part]
      rw [z,diff_zero]
    exact ⟨0,Grade.zero _ _ _,Reduced.zero _,diff_zero.trans q.symm⟩
  | succ n =>
    obtain ⟨w,hw,gw,ew⟩ := primitive h g e
    exact ⟨w,hw.grade rfl,gw,ew⟩

end Table

end Barratt.Sym

end

/-! Reconstruction on a simplex times a space. The prism gives
the reduced coboundary on the product. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Table
variable {S T U : Obj} {X Y ι : Type} [Fintype ι] {n m k : ℕ}
variable (b : Table T ι m)

variable {b} {a : X}

theorem split_cell (b : Table T ι m) (hc : Clean T) (hn : n ≤ m)
    {u : Op T} (h : Cycle n u) : ∃ (w : Op T) (c : ι → F₂),
    Grade n 0 w ∧ Reduced w ∧ (∀ j, n ≠ b.wt j → c j = 0) ∧
    diff w = u + ∑ j, c j • b.cell j := by
  obtain ⟨c,hc',e⟩ := b.span hn h
  have g : Grade (n+1) 0 (∑ j, c j • b.cell j) := by
    apply Grade.sum; intro j
    by_cases q : n = b.wt j
    · exact ((b.cycle j).dim.grade (by omega)).smul _
    rw [hc' _ q,zero_smul]; exact Grade.zero _ _ _
  have f : Reduced (∑ j, c j • b.cell j) :=
    Reduced.sum _ fun j => (b.cycle _).red.smul _
  obtain ⟨v,hv,gv,ev⟩ := red_primitive hc (h.dim.add (g.deg rfl)) (h.red.add f)
    (by rw [map_add,map_sum]; simp only [map_smul,e,add_self])
  exact ⟨v,c,hv,gv,hc',ev⟩

theorem model_left (b : Table T ι m) (hc : Clean T) (hn : n ≤ m)
    {u : Op (prod (delta a) T)} (hu : Grade (n+1) 0 u)
    (g : rest (axis (delta a) T) u = 0) (e : diff u = 0) :
    ∃ z, b.Fits n z ∧ b.step z = (u,0) := by
  let S := delta a
  let p := simplexSlide a
  have h : Cycle n (rest (other S T) u) :=
    ⟨(hu.deg rfl).rest _,red_other g,by rw [← rest_diff,e,rest_zero]⟩
  obtain ⟨v,c,hv,gv,hc',ev⟩ := b.split_cell hc hn h
  let w := (p.along T).run u + rest (right S T) v
  have gg : rest (axis S T) w = 0 := by
    rw [show w = _ + _ from rfl,rest_add,p.relative g,zero_add,rest_rest]
    exact gv.zero_map
  refine ⟨(w,units S c),⟨(hu.run _).add (hv.rest _),units_grade S hc',gg⟩,
    Prod.ext ?_ (funext fun _ => const_diff _ _)⟩
  change diff ((p.along T).run u + rest (right S T) v) + b.pack (units S c) = u
  rw [diff_add,← rest_diff,ev,rest_add,b.pack_units,simplex_product a _ e]
  change u + rest (right S T) (rest (other S T) u) +
    (rest (right S T) (rest (other S T) u) + _) + _ = u
  rw [← add_assoc,add_assoc u,cancel,add_zero,add_assoc,cancel,add_zero]

theorem model_exact (hc : Clean T) (hn : n ≤ m) {z : Panel (delta a) T ι}
    (h : b.Fits (n+1) z) (e : b.step z = 0) : ∃ y, b.Fits n y ∧ b.step y = z := by
  obtain ⟨w,hw,he⟩ := model_right h e
  let y : Panel (delta a) T ι := (0,w)
  have hy : b.Fits n y := ⟨Grade.zero _ _ _,hw,rest_zero _⟩
  have g := h.add hy.step
  have g' : b.step (z+b.step y) = 0 := by rw [step_add,e,hy.square,zero_add]
  have ez : (z+b.step y).2 = 0 := funext fun i => by
    change z.2 i + diff (w i) = 0; rw [he,cancel]
  have l : diff (z+b.step y).1 + b.pack (z+b.step y).2 = 0 := congrArg Prod.fst g'
  rw [ez,pack_zero,add_zero] at l
  obtain ⟨v,hv,ev⟩ := b.model_left hc hn g.fst g.axis l
  rw [← ez,Prod.mk.eta] at ev
  exact ⟨v+y,hv.add hy,by rw [step_add,ev,add_assoc,panel_cancel,add_zero]⟩

end Table

end Barratt.Sym

end
