import Barratt.Sym.Value

/-! Eilenberg–Mac Lane objects in the tuple model. Cocycles
and primitives are represented strictly. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U : Obj} {X Y : Type} {u v w : Op S} {n m i : ℕ}

abbrev Form (X : Type) (n : ℕ) := {u : Co X F₂ // Len (n+1) u}
abbrev Label (X : Type) (n : ℕ) := {u : Co X F₂ // Len (n+1) u ∧ d u = 0}

def forms (n : ℕ) : Obj where
  el X := Form X n
  res f x := ⟨pull f x.1,x.2.pull _⟩
  pt := ⟨0,Len.zero _⟩
  res_pt _ := rfl
  res_id _ := Subtype.ext (pull_id _)
  res_res _ _ _ := Subtype.ext (pull_pull _ _ _)

def K (n : ℕ) : Obj where
  el X := Label X n
  res f x := ⟨pull f x.1,x.2.1.pull _,by rw [d_pull,x.2.2,pull_zero]⟩
  pt := ⟨0,Len.zero _,d_zero⟩
  res_pt _ := rfl
  res_id _ := Subtype.ext (pull_id _)
  res_res _ _ _ := Subtype.ext (pull_pull _ _ _)

def cob (n : ℕ) : Map (forms n) (K (n+1)) where
  app x := ⟨d x.1,x.2.d,d_d _⟩
  base := Subtype.ext d_zero
  natural _ _ := Subtype.ext (d_pull _ _)

def free (n : ℕ) : Op (forms n) := record (S := forms n) (fun x => x.1)
def fund (n : ℕ) : Op (K n) := record (S := K n) (fun x => x.1)

theorem eval_free (x : (forms n).el X) : eval (free n) x = x.1 :=
  eval_record (a := fun {T} (s : (forms n).el T) => s.1) (fun _ _ => rfl) x

theorem eval_fund (x : (K n).el X) : eval (fund n) x = x.1 :=
  eval_record (a := fun {T} (s : (K n).el T) => s.1) (fun _ _ => rfl) x

theorem free_dim (n : ℕ) : Degree n (free n) := by
  intro X x; rw [eval_free]; exact x.2

theorem free_red (n : ℕ) : Reduced (free n) := by intro X; rw [eval_free]; rfl

theorem fund_cycle (n : ℕ) : Cycle n (fund n) := by
  refine ⟨?_,?_,?_⟩
  · intro X x; rw [eval_fund]; exact x.2.1
  · intro X; rw [eval_fund]; rfl
  · apply op_ext; intro X x; rw [eval_diff,eval_fund,eval_zero]; exact x.2.2

theorem free_diff (n : ℕ) : diff (free n) = rest (cob n) (fund (n+1)) := by
  apply op_ext; intro X x; rw [eval_diff,eval_free,eval_rest,eval_fund]; rfl

def describe (h : Degree n u) (g : Reduced u) : Map S (forms n) where
  app s := ⟨eval u s,h s⟩
  base := by intro X; exact Subtype.ext (g (X := X))
  natural _ _ := Subtype.ext (eval_res _ _ _)

def classify (h : Cycle n u) : Map S (K n) where
  app s := ⟨eval u s,h.dim s,h.eval_closed s⟩
  base := by intro X; exact Subtype.ext (h.red (X := X))
  natural _ _ := Subtype.ext (eval_res _ _ _)

theorem describe_free (h : Degree n u) (g : Reduced u) :
    rest (describe h g) (free n) = u := by
  apply op_ext; intro X x; rw [eval_rest,eval_free]; rfl

theorem classify_fund (h : Cycle n u) : rest (classify h) (fund n) = u := by
  apply op_ext; intro X x; rw [eval_rest,eval_fund]; rfl

theorem classify_eq (f g : Map S (K n)) (h : rest f (fund n) = rest g (fund n)) :
    f = g := by
  apply Map.ext
  intro X x
  have e := congrArg (fun z => eval z x) h
  rw [eval_rest,eval_rest,eval_fund,eval_fund] at e
  exact Subtype.ext e

end Barratt.Sym

end

/-! A shifted grading for complexes of cochains. Length zero is
excluded, even for the leftmost term of a shifted complex. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U : Obj} {X Y : Type} {u v w : Op S} {n m i j : ℕ}

theorem eval_all (u : Op S) (x : S.el (Fin n)) :
    eval u x (List.ofFn id) = u n x := congrFun (congrFun (record_eval u) n) x

def Grade (n i : ℕ) (u : Op S) : Prop :=
  ∀ j, j = 0 ∨ j+i ≠ n → ∀ x, u j x = 0

theorem Grade.zero (S : Obj) (n i : ℕ) : Grade n i (0 : Op S) := fun _ _ _ => rfl

theorem Grade.add (h : Grade n i u) (g : Grade n i v) : Grade n i (u+v) := by
  intro j hj x
  change u j x + v j x = 0
  rw [h _ hj,g _ hj,add_zero]

theorem Grade.to_zero (h : Grade n i u) (e : n ≤ i) : u = 0 := by
  funext j x
  exact h j (by omega) x

theorem Grade.deg (h : Grade n i u) (e : m+1+i = n) : Degree m u := by
  intro X x l hl
  exact h _ (Or.inr (show l.length+i ≠ n by omega)) _

theorem Degree.grade (h : Degree m u) (e : m+1+i = n) : Grade n i u := by
  intro j hj x
  rw [← eval_all u x]
  exact h x _ (by rw [List.length_ofFn]; omega)

theorem Grade.cases (h : Grade n i u) : u = 0 ∨ ∃ j, j+1+i = n ∧ Degree j u := by
  by_cases a : n ≤ i
  · exact Or.inl (h.to_zero a)
  exact Or.inr ⟨n-i-1,by omega,h.deg (by omega)⟩

theorem Grade.diff (h : Grade n i u) : Grade (n+1) i (Sym.diff u) := by
  rcases h.cases with rfl|⟨j,hj,h⟩
  · rw [diff_zero]; exact Grade.zero _ _ _
  exact h.diff.grade (by omega)

theorem Grade.rest (h : Grade n i u) (f : Map T S) : Grade n i (Sym.rest f u) :=
  fun _ hj _ => h _ hj _

theorem Grade.nil (h : Grade n i u) (x : S.el X) : eval u x [] = 0 :=
  h 0 (Or.inl rfl) _

theorem Grade.sum {ι : Type} {f : ι → Op S} (s : Finset ι)
    (h : ∀ a, Grade n i (f a)) : Grade n i (∑ a ∈ s, f a) := by
  intro j hj x
  simp only [Finset.sum_apply]
  exact Finset.sum_eq_zero (fun a _ => h a _ hj _)

def constOp (S : Obj) (a : F₂) : Op S := fun k _ => if k = 1 then a else 0

theorem eval_constOp (a : F₂) (x : S.el X) :
    eval (constOp S a) x = vertex (fun _ => a) := by
  funext l
  rcases l with _|⟨_,_|⟨_,_⟩⟩ <;> rfl

theorem const_deg (S : Obj) (a : F₂) : Degree 0 (constOp S a) := by
  intro X x l h
  exact if_neg h

@[simp] theorem const_diff (S : Obj) (a : F₂) : diff (constOp S a) = 0 := by
  apply op_ext; intro X x
  rw [eval_diff,eval_constOp,eval_zero]
  funext l
  rcases l with _|⟨x,_|⟨y,_|⟨z,l⟩⟩⟩
  · rfl
  · exact sub_zero _
  · change a - (a - 0) = 0; simp
  · exact (vertex_len (fun _ : X => a)).d _ (by simp)

theorem Reduced.mult_right (h : Reduced v) (i : ℕ) (u : Op S) :
    Reduced (Sym.mult i u v) := by
  intro X; rw [eval_mult,h,higher_right_zero]

@[simp] theorem mult_zero (i : ℕ) (u : Op S) : mult i u 0 = 0 := by
  apply op_ext; intro X x; rw [eval_mult,eval_zero,higher_right_zero]

@[simp] theorem zero_mult (i : ℕ) (u : Op S) : mult i 0 u = 0 := by
  apply op_ext; intro X x; rw [eval_mult,eval_zero,zero_higher]

theorem mult_add (i : ℕ) (u v w : Op S) : mult i (u+v) w = mult i u w + mult i v w := by
  apply op_ext; intro X x; simp only [eval_mult,eval_add,higher_add]

theorem mult_right_add (i : ℕ) (u v w : Op S) :
    mult i u (v+w) = mult i u v + mult i u w := by
  apply op_ext; intro X x; simp only [eval_mult,eval_add,higher_right_add]

theorem diff_prod (h : Grade n i u) (g : Grade m j v) :
    diff (mult 0 u v) = mult 0 (diff u) v + mult 0 u (diff v) := by
  apply op_ext; intro X x; simp only [eval_diff,eval_mult,eval_add,d_low _ _ (h.nil x) (g.nil x)]

end Barratt.Sym

end

/-! Unpointed changes in the first factor of a product. In
particular, simplex maps are determined by a single label. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U : Obj} {X Y : Type} {u v w : Op S} {n m i j : ℕ}

structure Raw (S T : Obj) where
  app : {X : Type} → S.el X → T.el X
  natural : ∀ {X Y : Type} (f : X → Y) (s : S.el Y), app (S.res f s) = T.res f (app s)

def Raw.pre (f : Raw S T) (v : Op T) : Op S := fun _ x => v _ (f.app x)

theorem Raw.eval_pre (f : Raw S T) (v : Op T) (x : S.el X) :
    eval (f.pre v) x = eval v (f.app x) := by
  funext l; rw [eval,Raw.pre,f.natural]; rfl

theorem Raw.pre_add (f : Raw S T) (v w : Op T) : f.pre (v+w) = f.pre v + f.pre w := rfl
@[simp] theorem Raw.pre_zero (f : Raw S T) : f.pre 0 = 0 := rfl

theorem Raw.pre_diff (f : Raw S T) (v : Op T) : f.pre (diff v) = diff (f.pre v) := by
  apply op_ext; intro X x; simp only [Raw.eval_pre,eval_diff]
theorem Raw.pre_mult (f : Raw S T) (v w : Op T) (i : ℕ) :
    f.pre (mult i v w) = mult i (f.pre v) (f.pre w) := by
  apply op_ext; intro X x; simp only [Raw.eval_pre,eval_mult]

theorem Grade.pre (h : Grade n i u) (f : Raw T S) : Grade n i (f.pre u) :=
  fun _ hj _ => h _ hj _

def Raw.lin (f : Raw S T) : Op T →ₗ[F₂] Op S :=
  ⟨⟨f.pre,f.pre_add⟩,fun _ _ => rfl⟩
theorem Raw.pre_sum {α : Type} (f : Raw S T) (a : α → Op T) (s : Finset α) :
    f.pre (∑ j ∈ s, a j) = ∑ j ∈ s, f.pre (a j) := map_sum f.lin _ _

def Raw.along (f : Raw S U) (T : Obj) : Raw (prod S T) (prod U T) where
  app x := (f.app x.1,x.2)
  natural g x := Prod.ext (f.natural g x.1) rfl

def axis (S T : Obj) := (ident S).pair (Map.zero S T)
def other (S T : Obj) := (Map.zero T S).pair (ident T)

def delta (a : X) : Obj where
  el Y := Y → X
  res f x := x ∘ f
  pt := fun _ => a
  res_pt _ := rfl
  res_id _ := rfl
  res_res _ _ _ := rfl

def label (a : X) (x : S.el X) : Raw (delta a) S where
  app g := S.res g x
  natural f g := (S.res_res f g x).symm

theorem label_id (a : X) (x : S.el X) : (label a x).app id = x := S.res_id _

def cross (u : Op S) (v : Op T) := mult 0 (rest (left S T) u) (rest (right S T) v)

theorem cross_pre (f : Raw U S) (u : Op S) (v : Op T) :
    (f.along T).pre (cross u v) = cross (f.pre u) v := by
  rw [cross,Raw.pre_mult]; rfl

theorem cross_add (u w : Op S) (v : Op T) :
    cross (u+w) v = cross u v + cross w v := by rw [cross,rest_add,mult_add]; rfl

@[simp] theorem zero_cross (v : Op T) : cross (0 : Op S) v = 0 := by
  rw [cross,rest_zero,zero_mult]

theorem cross_axis {v : Op T} (h : Reduced v) (u : Op S) :
    rest (axis S T) (cross u v) = 0 := by
  apply op_ext; intro X x
  rw [eval_rest,cross,eval_mult,eval_rest,eval_rest]
  change higher 0 _ (eval v T.pt) = 0
  rw [h,higher_right_zero]

theorem diff_cross {v : Op T} (h : Grade n i u) (g : Cycle m v) :
    diff (cross u v) = cross (diff u) v := by
  rw [cross,diff_prod (h.rest _) ((g.dim.grade rfl (i := 0)).rest _),
    ← rest_diff,← rest_diff,g.closed,rest_zero,mult_zero,add_zero]
  rfl

theorem grade_cross {v : Op T} (h : Grade n i u) (g : Degree i v) :
    Grade n 0 (cross u v) := by
  rcases h.cases with rfl|⟨j,hj,h⟩
  · rw [zero_cross]; exact Grade.zero _ _ _
  exact ((h.rest _).mult (g.rest _) 0).grade (by omega)

end Barratt.Sym

end

/-! Prism on symmetric simplicial objects. A simplex factor
contracts relative to the second axis. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U : Obj} {X Y : Type} {u v w : Op S} {n m i j : ℕ}

def edge (b : Bool) (x : X) := (b,x)
def sides (f : X → Y) (x : Bool × X) := (x.1,f x.2)

structure Slide (S T : Obj) where
  act : {X : Type} → S.el X → T.el (Bool × X)
  natural : ∀ {X Y : Type} (f : X → Y) (x : S.el Y),
    act (S.res f x) = T.res (sides f) (act x)

def Slide.face (h : Slide S T) (b : Bool) : Raw S T where
  app x := T.res (edge b) (h.act x)
  natural f x := by rw [h.natural,T.res_res,T.res_res]; rfl

def Slide.run (h : Slide S T) (v : Op T) : Op S :=
  record (S := S) (fun x => prism (edge false) (edge true) (eval v (h.act x)))

theorem Slide.eval_run (h : Slide S T) (v : Op T) (x : S.el X) :
    eval (h.run v) x = prism (edge false) (edge true) (eval v (h.act x)) := by
  apply eval_record (a := fun y => prism (edge false) (edge true) (eval v (h.act y)))
  intro X Y f y
  dsimp only
  rw [h.natural,eval_res,prism_post,prism_pre]
  rfl

theorem Slide.formula (h : Slide S T) (v : Op T) :
    diff (h.run v) + h.run (diff v) = (h.face true).pre v + (h.face false).pre v := by
  apply op_ext
  intro X x
  rw [eval_add,eval_diff,eval_run,eval_run,eval_diff,prism_formula,sub_two,eval_add,
    Raw.eval_pre,Raw.eval_pre]
  simp only [face,eval_res]

theorem Slide.closed (h : Slide S T) (v : Op T) (g : diff v = 0) :
    diff (h.run v) = (h.face true).pre v + (h.face false).pre v := by
  have e : h.run 0 = 0 := by apply op_ext; intro Y y; rw [eval_run,eval_zero,prism_zero,eval_zero]
  simpa only [g,e,add_zero] using h.formula v

theorem Grade.run (h : Grade (n+1) i u) (f : Slide T S) :
    Grade n i (f.run u) := by
  intro j hj x
  rw [← eval_all (f.run u) x,f.eval_run]
  by_cases e : j = 0
  · subst j
    rw [List.ofFn_zero,prism_nil]
  have z : part (j+1) (eval u (f.act x)) = 0 := by
    funext l
    unfold part
    split
    · exact h l.length (by omega) _
    · rfl
  suffices ∀ (l : List (Fin j)) (v : Co (Bool × Fin j) F₂),
      part (l.length+1) v = 0 → prism (edge false) (edge true) v l = 0 by
    apply this
    rwa [List.length_ofFn]
  intro l
  induction l with
  | nil => intros; rfl
  | cons y l ih =>
    intro v hv
    have eq (k : List (Bool × Fin j)) (hk : k.length = l.length+2) : v k = 0 := by
      simpa [part,hk] using congrFun hv k
    rw [prism_cons,eq _ (by simp),ih,sub_zero]
    funext k
    simp only [part,front_apply,Pi.zero_apply]
    split
    · exact eq _ (by rw [List.length_cons]; omega)
    · rfl

def simplexSlide (a : X) : Slide (delta a) (delta a) where
  act f y := if y.1 then f y.2 else a
  natural _ _ := rfl

def Slide.along (f : Slide S S) (T : Obj) : Slide (prod S T) (prod S T) where
  act z := (f.act z.1,T.res Prod.snd z.2)
  natural g z := Prod.ext (f.natural g z.1) (by
    change T.res Prod.snd (T.res g z.2) = T.res (sides g) (T.res Prod.snd z.2)
    rw [T.res_res,T.res_res]; rfl)

theorem simplex_homotopy (a : X) (v : Op (delta a)) (e : diff v = 0) :
    diff ((simplexSlide a).run v) = v + rest (Map.zero (delta a) (delta a)) v :=
  (simplexSlide a).closed v e

theorem simplex_product (a : X) (v : Op (prod (delta a) T)) (e : diff v = 0) :
    diff (((simplexSlide a).along T).run v) =
      v + rest (right (delta a) T) (rest (other (delta a) T) v) := by
  rw [Slide.closed _ _ e]
  have hh (b : Bool) {Y : Type} (z : (prod (delta a) T).el Y) :
      ((((simplexSlide a).along T).face b).app z).2 = z.2 := by
    change T.res (edge b) (T.res Prod.snd z.2) = z.2
    rw [T.res_res]; exact T.res_id _
  congr 1
  · funext n x; exact congrArg (v n) (Prod.ext rfl (hh true x))
  · funext n x; exact congrArg (v n) (Prod.ext rfl (hh false x))

theorem Slide.relative (f : Slide S S) {v : Op (prod S T)} (h : rest (axis S T) v = 0) :
    rest (axis S T) ((f.along T).run v) = 0 := by
  apply op_ext
  intro Y y
  have e : (f.along T).act ((axis S T).app y) = (axis S T).app (f.act y) :=
    Prod.ext rfl (T.res_pt _)
  rw [eval_rest,eval_run,e,← eval_rest,h,eval_zero,prism_zero,eval_zero]

end Barratt.Sym

end
