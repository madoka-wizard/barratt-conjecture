import Barratt.AS.Sq.Susp
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Symmetric simplicial objects for cochain operations. A simplex
may have an arbitrary type of vertices. Evaluations on finite sets
of vertices determine all cochains used here. -/
noncomputable section
namespace Barratt.Sym
open AS


structure Obj where
  el : Type → Type
  res : {X Y : Type} → (X → Y) → el Y → el X
  pt : {X : Type} → el X
  res_pt : ∀ {X Y : Type} (f : X → Y), res f pt = pt
  res_id : ∀ {X : Type} (s : el X), res id s = s
  res_res : ∀ {X Y Z : Type} (f : X → Y) (g : Y → Z) (s : el Z),
    res f (res g s) = res (g ∘ f) s

attribute [simp] Obj.res_pt Obj.res_id

structure Map (S T : Obj) where
  app : {X : Type} → S.el X → T.el X
  base : ∀ {X : Type}, app (S.pt (X := X)) = T.pt
  natural : ∀ {X Y : Type} (f : X → Y) (s : S.el Y), app (S.res f s) = T.res f (app s)

attribute [simp] Map.base

variable {S T U V : Obj} {X Y Z : Type}
def ident (S : Obj) : Map S S := ⟨fun s => s,rfl,fun _ _ => rfl⟩

def Map.then (f : Map S T) (g : Map T U) : Map S U where
  app x := g.app (f.app x)
  base := by simp
  natural a s := by rw [f.natural,g.natural]

theorem Map.ext {f g : Map S T} (h : ∀ {X : Type} (x : S.el X), f.app x = g.app x) :
    f = g := by
  cases f; cases g
  congr 1
  funext X x
  exact h x

def Map.zero (S T : Obj) : Map S T := ⟨fun _ => T.pt,rfl,fun _ _ => (T.res_pt _).symm⟩

def prod (S T : Obj) : Obj where
  el X := S.el X × T.el X
  res f x := (S.res f x.1,T.res f x.2)
  pt := (S.pt,T.pt)
  res_pt _ := Prod.ext (S.res_pt _) (T.res_pt _)
  res_id _ := Prod.ext (S.res_id _) (T.res_id _)
  res_res f g x := Prod.ext (S.res_res f g x.1) (T.res_res f g x.2)

def left (S T : Obj) : Map (prod S T) S := ⟨fun x => x.1,rfl,fun _ _ => rfl⟩
def right (S T : Obj) : Map (prod S T) T := ⟨fun x => x.2,rfl,fun _ _ => rfl⟩

def Map.pair (f : Map S T) (g : Map S U) : Map S (prod T U) where
  app x := (f.app x,g.app x)
  base := Prod.ext f.base g.base
  natural a s := Prod.ext (f.natural a s) (g.natural a s)

def swap (S T : Obj) : Map (prod S T) (prod T S) := (right S T).pair (left S T)

/-- A cochain need not be homogeneous. Its index counts the vertices. -/
abbrev Op (S : Obj) := (n : ℕ) → S.el (Fin n) → F₂

def rest (f : Map S T) (u : Op T) : Op S := fun n x => u n (f.app x)

def eval (u : Op S) (x : S.el X) : Co X F₂ := fun l => u l.length (S.res l.get x)

theorem eval_res (u : Op S) (f : X → Y) (x : S.el Y) :
    eval u (S.res f x) = pull f (eval u x) := by
  funext l
  unfold eval
  rw [Obj.res_res,pull_apply]
  suffices ∀ (n : ℕ) (g : Fin n → Y) (e : n = l.length),
      (∀ j, g j = f (l.get (Fin.cast e j))) →
      u l.length (S.res (f ∘ l.get) x) = u n (S.res g x) by
    apply this _ _ (List.length_map _)
    intro j; simp
  intro n g e he
  subst n
  rw [show g = f ∘ l.get from funext he]

theorem eval_rest (f : Map S T) (u : Op T) (x : S.el X) :
    eval (rest f u) x = eval u (f.app x) := by
  funext l; rw [eval,rest,f.natural]; rfl

end Barratt.Sym

end

/-! Evaluation detects equality and constructs natural cochain
operations by taking the list of all vertices in the given order. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U : Obj} {X Y : Type} {u v w : Op S} {n m i : ℕ}

abbrev Family (S : Obj) := {X : Type} → S.el X → Co X F₂

def natural (a : Family S) :=
  ∀ {X Y : Type} (f : X → Y) (x : S.el Y), a (S.res f x) = pull f (a x)

def record (a : Family S) : Op S :=
  fun _ x => a x (List.ofFn id)

theorem eval_record {a : Family S} (h : natural a) (x : S.el X) :
    eval (record a) x = a x := by
  funext l
  simp only [eval,record]
  have he : a (S.res l.get x) = pull l.get (a x) := h l.get x
  rw [he,pull_apply,List.map_ofFn,Function.comp_id,List.ofFn_get]

theorem record_eval (u : Op S) : record (S := S) (fun x => eval u x) = u := by
  funext n x
  change u (List.ofFn (id : Fin n → Fin n)).length
    (S.res (List.ofFn (id : Fin n → Fin n)).get x) = u n x
  suffices ∀ (m : ℕ) (g : Fin m → Fin n) (e : m = n),
      (∀ j, g j = Fin.cast e j) → u m (S.res g x) = u n x by
    apply this _ _ (List.length_ofFn)
    intro j; simp; rfl
  intro m g e he
  subst m
  rw [show g = id from funext he,S.res_id]

theorem op_ext (h : ∀ {X : Type} (x : S.el X), eval u x = eval v x) : u = v := by
  rw [← record_eval u,← record_eval v]
  exact funext fun _ => funext fun x => congrFun (h x) _

@[simp] theorem eval_zero (x : S.el X) : eval 0 x = 0 := rfl
@[simp] theorem eval_add (u v : Op S) (x : S.el X) :
    eval (u+v) x = eval u x + eval v x := rfl
@[simp] theorem eval_sub (u v : Op S) (x : S.el X) :
    eval (u-v) x = eval u x - eval v x := rfl
@[simp] theorem eval_smul (t : F₂) (u : Op S) (x : S.el X) :
    eval (t • u) x = t • eval u x := rfl

theorem cancel (u : Op S) : u+u = 0 :=
  op_ext (fun _ => twice_zero _)
theorem minus (u v : Op S) : u-v = u+v := op_ext (fun _ => sub_two _ _)

def diff (u : Op S) : Op S := record (S := S) (fun x => d (eval u x))
def piece (n : ℕ) (u : Op S) : Op S := record (S := S) (fun x => part n (eval u x))
def mult (i : ℕ) (u v : Op S) : Op S :=
  record (S := S) (fun x => higher i (eval u x) (eval v x))
def square (n i : ℕ) (u : Op S) : Op S := record (S := S) (fun x => sq n i (eval u x))

@[simp] theorem eval_diff (u : Op S) (x : S.el X) : eval (diff u) x = d (eval u x) := by
  apply eval_record (a := fun y => d (eval u y))
  intro X Y f y; dsimp only; rw [eval_res,d_pull]

@[simp] theorem eval_piece (n : ℕ) (u : Op S) (x : S.el X) :
    eval (piece n u) x = part n (eval u x) := by
  apply eval_record (a := fun y => part n (eval u y))
  intro X Y f y; dsimp only; rw [eval_res]
  funext l; simp [part]

@[simp] theorem eval_mult (i : ℕ) (u v : Op S) (x : S.el X) :
    eval (mult i u v) x = higher i (eval u x) (eval v x) := by
  apply eval_record (a := fun y => higher i (eval u y) (eval v y))
  intro X Y f y; dsimp only; rw [eval_res,eval_res,pull_higher]

@[simp] theorem eval_square (n i : ℕ) (u : Op S) (x : S.el X) :
    eval (square n i u) x = sq n i (eval u x) := by
  apply eval_record (a := fun y => sq n i (eval u y))
  intro X Y f y; dsimp only; rw [eval_res,sq_pull]

@[simp] theorem diff_zero : diff (0 : Op S) = 0 := by apply op_ext; intros; simp
@[simp] theorem diff_add (u v : Op S) : diff (u+v) = diff u + diff v := by
  apply op_ext; intros; simp
@[simp] theorem diff_diff (u : Op S) : diff (diff u) = 0 := by apply op_ext; intros; simp

theorem diff_piece (n : ℕ) (u : Op S) : diff (piece n u) = piece (n+1) (diff u) := by
  apply op_ext; intros; simp only [eval_diff,eval_piece,d_part]

end Barratt.Sym

end

/-! Grading, reduction at the base simplex, and cocycles. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U : Obj} {X Y : Type} {u v w : Op S} {n m i : ℕ}

def Degree (n : ℕ) (u : Op S) := ∀ ⦃X : Type⦄ (x : S.el X), Len (n+1) (eval u x)
def Reduced (u : Op S) := ∀ ⦃X : Type⦄, eval u (S.pt (X := X)) = 0

structure Cycle (n : ℕ) (u : Op S) : Prop where
  dim : Degree n u
  red : Reduced u
  closed : diff u = 0

theorem Degree.nil (h : Degree n u) (x : S.el X) : eval u x [] = 0 := (h x).nil
theorem Degree.zero (S : Obj) (n : ℕ) : Degree n (0 : Op S) := fun ⦃_⦄ _ => Len.zero _
theorem Degree.add (h : Degree n u) (g : Degree n v) : Degree n (u+v) :=
  fun ⦃_⦄ x => (h x).add (g x)
theorem Degree.diff (h : Degree n u) : Degree (n+1) (Sym.diff u) := by
  intro X x; rw [eval_diff]; exact (h x).d
theorem Degree.rest (h : Degree n u) (f : Map T S) : Degree n (Sym.rest f u) := by
  intro X x; rw [eval_rest]; exact h _
theorem Degree.piece (h : Degree n u) : Sym.piece (n+1) u = u := by
  apply op_ext; intro X x; rw [eval_piece,(h x).part]
theorem piece_degree (n : ℕ) (u : Op S) : Degree n (piece (n+1) u) := by
  intro X x; rw [eval_piece]; exact part_len _ _
theorem Degree.square (h : Degree n u) (i : ℕ) : Degree (n+i) (Sym.square n i u) := by
  intro X x; rw [eval_square]; exact sq_len (h x) _
theorem Degree.mult (h : Degree n u) (g : Degree m v) (i : ℕ) :
    Degree (n+m-i) (Sym.mult i u v) := by
  intro X x; rw [eval_mult]; exact higher_len (h x) (g x) _

theorem Reduced.zero (S : Obj) : Reduced (0 : Op S) := by intro; rfl
theorem Reduced.add (h : Reduced u) (g : Reduced v) : Reduced (u+v) := by
  intro X; rw [eval_add,h,g,add_zero]
theorem Reduced.diff (h : Reduced u) : Reduced (Sym.diff u) := by
  intro X; rw [eval_diff,h,d_zero]
theorem Reduced.rest (h : Reduced u) (f : Map T S) : Reduced (Sym.rest f u) := by
  intro X; rw [eval_rest,f.base,h]
theorem Reduced.piece (h : Reduced u) (n : ℕ) : Reduced (Sym.piece n u) := by
  intro X; rw [eval_piece,h]; funext l; simp [part]
theorem Reduced.mult (h : Reduced u) (i : ℕ) (v : Op S) : Reduced (Sym.mult i u v) := by
  intro X; rw [eval_mult,h,zero_higher]
theorem Reduced.square (h : Reduced u) (n i : ℕ) : Reduced (Sym.square n i u) := by
  intro X; rw [eval_square,h,AS.sq]; split
  · rw [zero_higher]
  · rfl

@[simp] theorem rest_add (f : Map T S) (u v : Op S) : rest f (u+v) = rest f u + rest f v := rfl
@[simp] theorem rest_zero (f : Map T S) : rest f 0 = 0 := rfl
@[simp] theorem rest_id (u : Op S) : rest (ident S) u = u := rfl
theorem rest_rest (f : Map U T) (g : Map T S) (u : Op S) :
    rest f (rest g u) = rest (f.then g) u := rfl
theorem rest_diff (f : Map T S) (u : Op S) : rest f (diff u) = diff (rest f u) := by
  apply op_ext; intros; simp only [eval_rest,eval_diff]
theorem rest_square (f : Map T S) (n i : ℕ) (u : Op S) :
    rest f (square n i u) = square n i (rest f u) := by
  apply op_ext; intros; simp only [eval_rest,eval_square]
theorem rest_mult (f : Map T S) (i : ℕ) (u v : Op S) :
    rest f (mult i u v) = mult i (rest f u) (rest f v) := by
  apply op_ext; intros; simp only [eval_rest,eval_mult]

theorem Cycle.zero (S : Obj) (n : ℕ) : Cycle n (0 : Op S) :=
  ⟨Degree.zero S n,Reduced.zero S,diff_zero⟩
theorem Cycle.add (h : Cycle n u) (g : Cycle n v) : Cycle n (u+v) :=
  ⟨h.dim.add g.dim,h.red.add g.red,by rw [diff_add,h.closed,g.closed,zero_add]⟩
theorem Cycle.rest (h : Cycle n u) (f : Map T S) : Cycle n (Sym.rest f u) :=
  ⟨h.dim.rest f,h.red.rest f,by rw [← rest_diff,h.closed,rest_zero]⟩
theorem Cycle.eval_closed (h : Cycle n u) (x : S.el X) : d (eval u x) = 0 := by
  rw [← eval_diff,h.closed,eval_zero]
theorem Cycle.square (h : Cycle n u) (i : ℕ) : Cycle (n+i) (Sym.square n i u) := by
  refine ⟨h.dim.square _,h.red.square _ _,?_⟩
  apply op_ext; intro X x
  rw [eval_diff,eval_square,eval_zero,AS.sq]
  split
  · rw [d_square _ _ (h.dim.nil x),h.eval_closed,zero_higher,higher_right_zero,add_zero]
  · rw [d_zero]
theorem Cycle.prod (h : Cycle n u) (g : Cycle m v) : Cycle (n+m) (mult 0 u v) := by
  refine ⟨h.dim.mult g.dim 0,h.red.mult _ _,?_⟩
  apply op_ext; intro X x
  rw [eval_diff,eval_mult,eval_zero,d_low _ _ (h.dim.nil _) (g.dim.nil _),
    h.eval_closed,g.eval_closed,zero_higher,higher_right_zero,add_zero]

end Barratt.Sym

end

/-! Working modulo coboundaries. The augmentation and base
simplex are split off when choosing a primitive. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U : Obj} {X Y : Type} {u v w : Op S} {n m i : ℕ}

theorem binary (t : F₂) : t = 0 ∨ t = 1 := by revert t; decide

def differential (S : Obj) : Op S →ₗ[F₂] Op S where
  toFun := diff
  map_add' := diff_add
  map_smul' t v := by
    change diff _ = t • diff v
    rcases binary t with rfl|rfl <;> simp

abbrev Classes (S : Obj) := Op S ⧸ LinearMap.range (differential S)
def cls : Op S →ₗ[F₂] Classes S := (LinearMap.range (differential S)).mkQ

theorem eq_cls : cls u = cls v ↔ ∃ w, diff w = u+v := by
  rw [← minus]
  exact Submodule.Quotient.eq _

theorem zero_cls : cls u = 0 ↔ ∃ w, diff w = u := Submodule.Quotient.mk_eq_zero _

@[simp] theorem cls_diff (u : Op S) : cls (diff u) = 0 :=
  zero_cls.mpr ⟨_,rfl⟩

theorem add_self (z : Classes S) : z+z = 0 := by
  obtain ⟨x,rfl⟩ := (LinearMap.range (differential S)).mkQ_surjective z
  change cls x + cls x = 0
  rw [← map_add,cancel,map_zero]

theorem rev_add {x y : Classes S} : x+y = 0 ↔ x = y := by
  constructor
  · intro h
    exact add_right_cancel (h.trans (add_self y).symm)
  · rintro rfl; exact add_self _

def restrictLinear (f : Map S T) : Op T →ₗ[F₂] Op S :=
  ⟨⟨rest f,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def res (f : Map S T) : Classes T →ₗ[F₂] Classes S :=
  (LinearMap.range (differential T)).liftQ (cls.comp (restrictLinear f)) (by
    rintro _ ⟨x,rfl⟩
    change cls (rest f (diff x)) = 0
    rw [rest_diff,cls_diff])

@[simp] theorem res_cls (f : Map S T) (v : Op T) : res f (cls v) = cls (rest f v) := rfl

def splitBase (u : Op S) : Op S := u + rest (Map.zero S S) u

theorem split_red (u : Op S) : Reduced (splitBase u) := by
  intro X
  rw [splitBase,eval_add,eval_rest]
  exact twice_zero _

theorem Reduced.splitBase (h : Reduced u) : Sym.splitBase u = u := by
  apply op_ext
  intro X x
  rw [Sym.splitBase,eval_add,eval_rest,show (Map.zero S S).app x = S.pt from rfl,h,add_zero]

theorem diff_split (u : Op S) : diff (splitBase u) = splitBase (diff u) := by
  rw [splitBase,splitBase,diff_add,rest_diff]

theorem primitive (h : Degree (n+1) u) (g : Reduced u) (e : cls u = 0) :
    ∃ w, Degree n w ∧ Reduced w ∧ diff w = u := by
  obtain ⟨w,hw⟩ := zero_cls.mp e
  exact ⟨_,piece_degree n (splitBase w),(split_red w).piece _,by
    rw [diff_piece,diff_split,hw,g.splitBase,h.piece]⟩

theorem eq_primitive (a : Cycle (n+1) u) (b : Cycle (n+1) v) (e : cls u = cls v) :
    ∃ w, Degree n w ∧ Reduced w ∧ diff w = u+v :=
  primitive (a.dim.add b.dim) (a.red.add b.red) (by rw [map_add,e,add_self])

def group (S : Obj) (n : ℕ) : Submodule F₂ (Classes S) where
  carrier := {z | ∃ u, Cycle n u ∧ cls u = z}
  zero_mem' := ⟨_,Cycle.zero _ _,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩
    exact ⟨_,hv.add hw,map_add _ _ _⟩
  smul_mem' := by
    rintro t _ ⟨v,hv,rfl⟩
    rcases binary t with rfl|rfl
    · rw [zero_smul]; exact ⟨_,Cycle.zero _ _,map_zero _⟩
    · rw [one_smul]; exact ⟨_,hv,rfl⟩

theorem Cycle.mem (h : Cycle n u) : cls u ∈ group S n := ⟨u,h,rfl⟩

end Barratt.Sym

end
