import Barratt.Sym.Slide

/-! Extra vertex and its fiber. Dropping the extra vertex supplies
a contracting homotopy on the path object. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U : Obj} {X Y : Type} {u v w : Op S} {n m i : ℕ}

def path (S : Obj) : Obj where
  el X := S.el (Option X)
  res f x := S.res (Option.map f) x
  pt := S.pt
  res_pt _ := S.res_pt _
  res_id x := by rw [Option.map_id,S.res_id]
  res_res f g x := by rw [S.res_res,Option.map_comp_map]

def forget (S : Obj) : Map (path S) S where
  app x := S.res some x
  base := S.res_pt _
  natural f x := by
    change S.res some (S.res (Option.map f) x) = S.res f (S.res some x)
    rw [Obj.res_res,Obj.res_res]; rfl

def loop (S : Obj) : Obj where
  el X := {x : (path S).el X // (forget S).app x = S.pt}
  res f x := ⟨(path S).res f x.1,by rw [Map.natural,x.2,S.res_pt]⟩
  pt := ⟨(path S).pt,(forget S).base⟩
  res_pt _ := Subtype.ext ((path S).res_pt _)
  res_id _ := Subtype.ext ((path S).res_id _)
  res_res _ _ _ := Subtype.ext ((path S).res_res _ _ _)

def fiber (S : Obj) : Map (loop S) (path S) := ⟨fun x => x.1,rfl,fun _ _ => rfl⟩

def insert (u : Op S) : Op (path S) :=
  record (S := path S) (fun x => pull some (front none (eval u x)))

theorem eval_insert (u : Op S) (x : (path S).el X) :
    eval (insert u) x = pull some (front none (eval u x)) := by
  apply eval_record (S := path S) (a := fun x => pull some (front none (eval u x)))
  intro X Y f y
  change pull some (front none (eval u (S.res (Option.map f) y))) =
    pull f (pull some (front none (eval u y)))
  rw [eval_res,front_pull,pull_pull,pull_pull]; rfl

theorem diff_insert (u : Op S) :
    diff (insert u) + insert (diff u) = rest (forget S) u := by
  apply op_ext
  intro X x
  rw [eval_add,eval_diff,eval_insert,eval_insert,eval_diff,d_pull,front_d,eval_rest,pull_sub]
  rw [add_comm,sub_add_cancel]
  exact (eval_res _ _ _).symm

def merge {X : Type} : Option (Option X) → Option X
  | none => none
  | some x => x

def duplicate (S : Obj) : Map (path S) (path (path S)) where
  app x := S.res merge x
  base := S.res_pt _
  natural f x := by
    change S.res merge (S.res (Option.map f) x) =
      S.res (Option.map (Option.map f)) (S.res merge x)
    rw [S.res_res,S.res_res]
    apply congrArg (fun a => S.res a x)
    funext y
    rcases y with _|(_|y) <;> rfl

def contract (u : Op (path S)) := rest (duplicate S) (insert u)

theorem contract_eq (u : Op (path S)) :
    diff (contract u) + contract (diff u) = u := by
  rw [contract,contract,← rest_diff,← rest_add,diff_insert,rest_rest]
  have e : (duplicate S).then (forget (path S)) = ident (path S) := by
    apply Map.ext
    intro X x
    change S.res (Option.map some) (S.res merge x) = x
    rw [S.res_res,show merge ∘ Option.map (@some X) = id by funext a; cases a <;> rfl,S.res_id]
  rw [e,rest_id]

@[simp] theorem insert_zero : insert (0 : Op S) = 0 := by
  apply op_ext; intro X x; rw [eval_insert]; rfl

theorem path_acyclic {v : Op (path S)} (e : diff v = 0) : cls v = 0 := by
  apply zero_cls.mpr
  refine ⟨contract v,?_⟩
  have g := contract_eq v
  have ez : contract (0 : Op (path S)) = 0 := by rw [contract,insert_zero,rest_zero]
  rwa [e,ez,add_zero] at g

end Barratt.Sym

end

/-! Strict suspension identities for reduced cochains in the
extra-vertex model. Suspended products have zero trace. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U : Obj} {X Y : Type} {u v w : Op S} {n m i : ℕ}

theorem Degree.insert (h : Degree (n+1) u) : Degree n (Sym.insert u) := by
  intro X x; rw [eval_insert]; exact ((h x).front none).pull _

theorem Reduced.insert (h : Reduced u) : Reduced (Sym.insert u) := by
  intro X
  rw [eval_insert,show (path S).pt (X := X) = S.pt from rfl,h]
  rfl

theorem Reduced.zero_map (h : Reduced u) : Sym.rest (Map.zero T S) u = 0 := by
  apply op_ext
  intro X x
  rw [eval_rest,show (Map.zero T S).app x = S.pt from rfl,h,eval_zero]

def trace (u : Op S) := rest (fiber S) (insert u)

theorem eval_trace (u : Op S) (x : (loop S).el X) :
    eval (trace u) x = pull some (front none (eval u x.1)) := by
  rw [trace,eval_rest,eval_insert]; rfl

theorem Degree.trace (h : Degree (n+1) u) : Degree n (Sym.trace u) := h.insert.rest _
theorem Reduced.trace (h : Reduced u) : Reduced (Sym.trace u) := h.insert.rest _

theorem Reduced.trace_diff (h : Reduced u) :
    Sym.trace (Sym.diff u) = Sym.diff (Sym.trace u) := by
  have g : (fiber S).then (forget S) = Map.zero (loop S) S := Map.ext (fun x => x.2)
  have e := congrArg (Sym.rest (fiber S)) (diff_insert u)
  rw [rest_add,rest_diff,rest_rest,g,h.zero_map] at e
  exact add_left_cancel (e.trans (cancel _).symm)

@[simp] theorem trace_zero : trace (0 : Op S) = 0 := by rw [trace,insert_zero,rest_zero]
theorem trace_add (u v : Op S) : trace (u+v) = trace u + trace v := by
  apply op_ext; intro X x; simp only [eval_add,eval_trace]; rfl

theorem Cycle.trace (h : Cycle (n+1) u) : Cycle n (Sym.trace u) :=
  ⟨h.dim.trace,h.red.trace,by rw [← h.red.trace_diff,h.closed,trace_zero]⟩

theorem Reduced.off (h : Reduced u) (x : (loop S).el X) :
    pull some (eval u x.1) = 0 := by
  rw [← eval_res,show S.res some x.1 = S.pt from x.2,h]

theorem trace_mult (g : Reduced v) (i : ℕ) :
    trace (mult (i+1) u v) = mult i (trace v) (trace u) := by
  apply op_ext
  intro X x
  rw [eval_trace,eval_mult,front_higher,pull_add,pull_higher,pull_higher,g.off x,
    higher_right_zero,add_zero,eval_mult,eval_trace,eval_trace]

theorem trace_cup (h : Degree (n+1) u) (g : Reduced v) : trace (mult 0 u v) = 0 := by
  apply op_ext
  intro X x
  rw [eval_trace,eval_mult,higher_zero,front_cup,h x.1 [none] (by simp),scale_zero,
    zero_add,pull_cup,g.off x,cup_zero,eval_zero]

theorem trace_square (h : Degree (n+1) u) (g : Reduced u) (i : ℕ) :
    trace (square (n+1) i u) = square n i (trace u) := by
  by_cases e : i ≤ n
  · have a : square (n+1) i u = mult (n-i+1) u u := by
      apply op_ext; intro X x
      rw [eval_square,AS.sq,if_pos (by omega),show n+1-i=n-i+1 by omega,eval_mult]
    rw [a,trace_mult g]
    apply op_ext; intro X x
    rw [eval_mult,eval_square,AS.sq,if_pos e]
  have z : square n i (trace u) = 0 := by
    apply op_ext; intro X x
    rw [eval_square,sq_unstable (by omega),eval_zero]
  rw [z]
  by_cases f : i = n+1
  · subst i
    have a : square (n+1) (n+1) u = mult 0 u u := by
      apply op_ext; intro X x
      rw [eval_square,sq_top,eval_mult,higher_zero]
    rw [a,trace_cup h g]
  · have a : square (n+1) i u = 0 := by
      apply op_ext; intro X x
      rw [eval_square,sq_unstable (by omega),eval_zero]
    rw [a,trace_zero]

end Barratt.Sym

end

/-! Unaugmented cohomology on a simplex, and linearity of
operations on finite sums. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U : Obj} {X Y : Type} {u v w : Op S} {n m i j : ℕ}

theorem Grade.cut (h : Grade 1 0 u) : Degree 0 u := h.deg rfl

def put (a : X) : Map (delta a) (path (delta a)) where
  app f := fun y => y.elim a f
  base := by intro Y; funext x; cases x <;> rfl
  natural g f := by funext x; cases x <;> rfl

theorem simplex_primitive (a : X) {v : Op (delta a)} (h : Grade (n+1) i v)
    (e : diff v = 0) : ∃ (w : Op (delta a)) (c : F₂),
    Grade n i w ∧ (n ≠ i → c = 0) ∧ v = diff w + constOp (delta a) c := by
  have he : diff (rest (put a) (insert v)) = v := by
    have g := diff_insert v
    rw [e,insert_zero,add_zero] at g
    rw [← rest_diff,g,rest_rest]
    rfl
  rcases h.cases with rfl|⟨j,hj,h⟩
  · exact ⟨0,0,Grade.zero _ _ _,fun _ => rfl,by rw [diff_zero,zero_add]; funext k x; simp [constOp]⟩
  cases j with
  | zero =>
    let w := rest (put a) (insert v)
    refine ⟨0,w 0 (delta a).pt,Grade.zero _ _ _,fun hn => False.elim (by omega),?_⟩
    rw [diff_zero,zero_add]
    funext k x
    by_cases hk : k = 1
    · subst k
      rw [← he,← eval_all (diff _) x,eval_diff]
      change eval w x [] - 0 = w 0 (delta a).pt
      rw [sub_zero]
      exact congrArg (w 0) (funext fun z => Fin.elim0 z)
    · rw [h.grade (i := 0) rfl k (Or.inr (by omega)),constOp,if_neg hk]
  | succ j =>
    exact ⟨_,0,(h.insert.rest (put a)).grade (by omega),fun _ => rfl,by
      rw [he,show constOp (delta a) 0 = 0 by funext k x; simp [constOp],add_zero]⟩

theorem cross_unit {v : Op T} (g : Degree n v) (S : Obj) (a : F₂) :
    cross (constOp S a) v = a • rest (right S T) v := by
  apply op_ext
  intro X x
  rw [cross,eval_mult,higher_zero,eval_rest,eval_constOp,eval_smul,eval_rest]
  funext l
  rcases l with _|⟨y,l⟩
  · rw [cup_nil,Pi.smul_apply,g.nil,smul_zero]
  · rw [vertex_cup]; rfl

variable {α : Type}
theorem rest_sum (f : Map S T) (a : α → Op T) (s : Finset α) :
    rest f (∑ j ∈ s, a j) = ∑ j ∈ s, rest f (a j) := map_sum (restrictLinear f) _ _
theorem diff_sum (a : α → Op S) (s : Finset α) :
    diff (∑ j ∈ s, a j) = ∑ j ∈ s, diff (a j) := map_sum (differential S) _ _
theorem rest_smul (f : Map S T) (v : Op T) (c : F₂) : rest f (c • v) = c • rest f v := rfl
theorem diff_smul (u : Op S) (c : F₂) : diff (c • u) = c • diff u :=
  (differential S).map_smul c u
theorem rev_sum {v w : Op S} : v+w = 0 ↔ v = w := by
  constructor
  · intro h; exact add_right_cancel (h.trans (cancel w).symm)
  · rintro rfl; exact cancel _
theorem Reduced.sum {f : α → Op S} (s : Finset α) (h : ∀ a, Reduced (f a)) :
    Reduced (∑ a ∈ s, f a) := by
  intro X; funext l
  change (∑ a ∈ s, f a) l.length (S.res l.get S.pt) = 0
  simp only [Finset.sum_apply]
  exact Finset.sum_eq_zero (fun a _ => congrFun (h a (X := X)) l)
theorem Reduced.smul (h : Reduced u) (c : F₂) : Reduced (c • u) := by
  intro X; rw [eval_smul,h,smul_zero]
theorem Grade.smul (h : Grade n i u) (c : F₂) : Grade n i (c • u) := by
  intro j hj x
  change c • u j x = 0
  rw [h _ hj,smul_zero]

end Barratt.Sym

end

/-! A finite homogeneous basis through a fixed degree. The
differential below is the cone of external multiplication. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U : Obj} {X Y ι : Type} [Fintype ι] {n m k : ℕ}

structure Table (T : Obj) (ι : Type) [Fintype ι] (m : ℕ) where
  wt : ι → ℕ
  cell : ι → Op T
  cycle : ∀ a, Cycle (wt a) (cell a)
  small : ∀ a, wt a ≤ m
  span : ∀ {d : ℕ} {u : Op T}, d ≤ m → Cycle d u → ∃ c : ι → F₂,
    (∀ a, d ≠ wt a → c a = 0) ∧ cls u = ∑ a, c a • cls (cell a)
  indep : ∀ {d : ℕ} (c : ι → F₂), (∀ a, d ≠ wt a → c a = 0) →
    ∑ a, c a • cls (cell a) = 0 → ∀ a, c a = 0

abbrev Panel (S T : Obj) (ι : Type) := Op (prod S T) × (ι → Op S)

namespace Table
variable (b : Table T ι m)
def pack (z : ι → Op S) := ∑ a, cross (z a) (b.cell a)
def step (z : Panel S T ι) : Panel S T ι :=
  (diff z.1 + b.pack z.2,fun a => diff (z.2 a))

structure Fits (n : ℕ) (z : Panel S T ι) : Prop where
  fst : Grade n 0 z.1
  snd : ∀ a, Grade (n+1) (b.wt a) (z.2 a)
  axis : rest (Sym.axis S T) z.1 = 0

theorem pack_add (z y : ι → Op S) : b.pack (z+y) = b.pack z + b.pack y := by
  simp only [pack,Pi.add_apply,cross_add,Finset.sum_add_distrib]

@[simp] theorem pack_zero : b.pack (0 : ι → Op S) = 0 := by simp [pack]
@[simp] theorem step_zero : b.step (0 : Panel S T ι) = 0 := by
  exact Prod.ext (by change diff 0 + b.pack (0 : ι → Op S) = 0; simp)
    (funext fun _ => diff_zero)

theorem step_add (z y : Panel S T ι) : b.step (z+y) = b.step z + b.step y := by
  apply Prod.ext
  · simp only [step,Prod.fst_add,Prod.snd_add,diff_add,pack_add]
    abel
  · exact funext fun _ => diff_add _ _

def linear (S : Obj) : Panel S T ι →ₗ[F₂] Panel S T ι where
  toFun := b.step
  map_add' := b.step_add
  map_smul' t v := by
    change b.step _ = t • b.step v
    rcases binary t with rfl|rfl <;> simp

theorem pack_axis (z : ι → Op S) : rest (axis S T) (b.pack z) = 0 := by
  rw [pack,rest_sum]
  exact Finset.sum_eq_zero fun a _ => cross_axis (b.cycle a).red _

theorem pack_grade {z : ι → Op S} (h : ∀ a, Grade n (b.wt a) (z a)) :
    Grade n 0 (b.pack z) := Grade.sum _ fun a => grade_cross (h a) (b.cycle a).dim

theorem pack_diff {z : ι → Op S} (h : ∀ a, Grade n (b.wt a) (z a)) :
    diff (b.pack z) = b.pack (fun a => diff (z a)) := by
  rw [pack,diff_sum,pack]
  exact Finset.sum_congr rfl fun a _ => diff_cross (h a) (b.cycle a)

variable {b} {z y : Panel S T ι}
theorem Fits.zero (b : Table T ι m) (n : ℕ) (S : Obj) : b.Fits n (0 : Panel S T ι) :=
  ⟨Grade.zero _ _ _,fun _ => Grade.zero _ _ _,rest_zero _⟩
theorem Fits.add (h : b.Fits n z) (g : b.Fits n y) : b.Fits n (z+y) :=
  ⟨h.fst.add g.fst, fun a => (h.snd a).add (g.snd a),
    by rw [Prod.fst_add,rest_add,h.axis,g.axis,zero_add]⟩
theorem Fits.step (h : b.Fits n z) : b.Fits (n+1) (b.step z) :=
  ⟨h.fst.diff.add (b.pack_grade h.snd),fun a => (h.snd a).diff,
    by rw [Table.step,rest_add,rest_diff,h.axis,diff_zero,b.pack_axis,zero_add]⟩

theorem Fits.square (h : b.Fits n z) : b.step (b.step z) = 0 := by
  apply Prod.ext
  · simp only [Table.step,diff_add,diff_diff,b.pack_diff h.snd,zero_add,cancel,Prod.fst_zero]
  · exact funext fun _ => diff_diff _

end Table

end Barratt.Sym

end
