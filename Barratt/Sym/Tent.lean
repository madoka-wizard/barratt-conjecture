import Barratt.Sym.Ordinary

/-! A reduced cone in the tuple model. A label specifies the set
of non-apex vertices and a label of the base on just that set. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Tent
variable {S T U V : Obj} {X Y Z : Type} {n m i k d : ℕ}

abbrev Piece (S : Obj) (X : Type) := Σ a : X → Prop, S.el (Subtype a)

def Rel (S : Obj) (X : Type) (x y : Piece S X) := x.2 = S.pt ∧ y.2 = S.pt
abbrev Q (S : Obj) (X : Type) := Quot (Rel S X)
def mk (a : X → Prop) (x : S.el (Subtype a)) : Q S X := Quot.mk _ ⟨a,x⟩
def root (S : Obj) (X : Type) : Q S X := mk (S := S) (fun _ => False) S.pt

@[simp] theorem mk_root (a : X → Prop) : mk (S := S) a S.pt = root S X :=
  Quot.sound (r := Rel S X) (a := ⟨a,_⟩) (b := ⟨_,_⟩) ⟨rfl,rfl⟩

theorem same {a c : X → Prop} (h : ∀ x, a x ↔ c x) (x : S.el (Subtype a)) (y : S.el (Subtype c))
    (p : S.res (fun u : Subtype a => (⟨u.1,(h u.1).mp u.2⟩ : Subtype c)) y = x) :
    mk a x = mk c y := by
  obtain rfl : a = c := funext (fun z => propext (h z))
  change S.res id y = x at p
  rw [Obj.res_id] at p
  rw [p]

def cut (a : Y → Prop) (f : X → Y) : Subtype (a ∘ f) → Subtype a :=
  fun i => ⟨f i.1,i.2⟩

def take (S : Obj) (f : X → Y) : Q S Y → Q S X :=
  Quot.lift (fun x => mk (x.1 ∘ f) (S.res (cut x.1 f) x.2)) (by
    rintro ⟨a,x⟩ ⟨c,y⟩ ⟨hx,hy⟩
    change x=S.pt at hx
    change y=S.pt at hy
    simp [hx,hy])

theorem take_mk (f : X → Y) (a : Y → Prop) (x : S.el (Subtype a)) :
    take S f (mk a x) = mk (a ∘ f) (S.res (cut a f) x) := rfl

def cone (S : Obj) : Obj where
  el := Q S
  pt := root S _
  res := take S
  res_pt := by intro X Y f; rw [root,take_mk,Obj.res_pt,mk_root]
  res_id := by
    intro X x
    induction x using Quot.inductionOn with
    | h z =>
      change mk z.1 (S.res id z.2) = mk z.1 z.2
      rw [Obj.res_id]
  res_res := by
    intro X Y Z f g x
    induction x using Quot.inductionOn with
    | h z =>
      change mk _ (S.res _ (S.res _ z.2)) = mk _ (S.res _ z.2)
      rw [Obj.res_res]; rfl

def inc (S : Obj) : Map S (cone S) where
  app x := mk (fun _ => True) (S.res Subtype.val x)
  base := by intro X; rw [Obj.res_pt,mk_root]; rfl
  natural := by
    intro X Y f x
    change mk _ (S.res _ (S.res f x)) = take S f (mk _ (S.res _ x))
    rw [take_mk,Obj.res_res,Obj.res_res]; rfl

def alive {X : Type} : Option X → Prop
  | none => False
  | some _ => True

def read : Subtype (@alive X) → X
  | ⟨some x,_⟩ => x

def star (S : Obj) : Map S (path (cone S)) where
  app x := mk alive (S.res read x)
  base := by intro X; rw [Obj.res_pt,mk_root]; rfl
  natural := by
    intro X Y f x
    change mk alive (S.res read (S.res f x)) =
      take S (Option.map f) (mk alive (S.res read x))
    rw [take_mk]
    apply same (fun a => by cases a <;> rfl)
    rw [Obj.res_res,Obj.res_res,Obj.res_res]
    apply congrArg (fun g => S.res g x)
    funext a
    rcases a with ⟨_|y,h⟩
    · exact h.elim
    rfl

theorem foot (S : Obj) : (star S).then (forget (cone S)) = inc S := by
  apply Map.ext
  intro X x
  change take S some (mk alive (S.res read x)) = mk (fun _ => True) (S.res Subtype.val x)
  rw [take_mk,Obj.res_res]; rfl

end Tent

end Barratt.Sym

end

/-! The cone is left adjoint to adjoining an extra vertex. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Tent
variable {S T U V : Obj} {X Y Z : Type} {n m i k d : ℕ}

open scoped Classical

def pick (a : X → Prop) (x : X) : Option (Subtype a) := if h : a x then some ⟨x,h⟩ else none

theorem pick_cut (a : Y → Prop) (f : X → Y) :
    Option.map (cut a f) ∘ pick (a ∘ f) = pick a ∘ f := by
  funext x
  by_cases q : a (f x) <;> simp [pick,q,cut]

theorem pick_read : Option.map (@read X) ∘ pick alive = id := by
  funext x
  cases x <;> simp [pick,alive,read]

def spread (f : Map S (path T)) : Map (cone S) T where
  app := Quot.lift (fun x => T.res (pick x.1) (f.app x.2)) (by
    rintro ⟨a,x⟩ ⟨c,y⟩ ⟨hx,hy⟩
    change x=S.pt at hx
    change y=S.pt at hy
    simp only [hx,hy,Map.base]
    exact (T.res_pt _).trans (T.res_pt _).symm)
  base := by
    intro X
    change T.res (pick (fun _ : X => False)) (f.app S.pt) = T.pt
    rw [Map.base]; exact T.res_pt _
  natural := by
    intro X Y g y
    induction y using Quot.inductionOn with
    | h z =>
      change T.res (pick (z.1 ∘ g)) (f.app (S.res (cut z.1 g) z.2)) =
        T.res g (T.res (pick z.1) (f.app z.2))
      rw [f.natural]
      change T.res _ (T.res (Option.map (cut z.1 g)) (f.app z.2)) = _
      rw [Obj.res_res,Obj.res_res,pick_cut]

theorem spread_star (f : Map S (path T)) (x : S.el X) :
    (spread f).app ((star S).app x) = f.app x := by
  change T.res (pick alive) (f.app (S.res read x)) = f.app x
  rw [f.natural]
  change T.res (pick alive) (T.res (Option.map read) (f.app x)) = f.app x
  rw [Obj.res_res,pick_read,Obj.res_id]

theorem present (a : X → Prop) (x : S.el (Subtype a)) :
    (cone S).res (pick a) ((star S).app x) = mk a x := by
  change take S (pick a) (mk alive (S.res read x)) = _
  rw [take_mk]
  have e (i : X) : a i ↔ (alive ∘ pick a) i := by
    by_cases q : a i <;> simp [pick,q,alive]
  symm
  apply same e
  rw [Obj.res_res,Obj.res_res]
  have q : read ∘ cut alive (pick a) ∘
      (fun u : Subtype a => (⟨u.1,(e u.1).mp u.2⟩ : Subtype (alive ∘ pick a))) = id := by
    funext u
    apply Subtype.ext
    have r (v : Subtype (@alive (Subtype a))) : some (read v) = v.1 := by
      rcases v with ⟨_|y,h⟩
      · exact h.elim
      rfl
    apply congrArg Subtype.val
    apply Option.some.inj
    rw [Function.comp_apply,r]
    change pick a u.1 = some u
    simp [pick,u.2]
  rw [q,Obj.res_id]

theorem ext {f g : Map (cone S) T}
    (h : ∀ {X : Type} (x : S.el X), f.app ((star S).app x) = g.app ((star S).app x)) :
    f=g := by
  apply Map.ext
  intro X y
  induction y using Quot.inductionOn with
  | h z =>
    change f.app (mk z.1 z.2) = g.app (mk z.1 z.2)
    rw [← present,f.natural,g.natural,h]

theorem inc_app (x : S.el X) : (inc S).app x =
    (cone S).res some ((star S).app x) := congrArg (fun f => f.app x) (foot S).symm

theorem spread_inc (f : Map S (path T)) : (inc S).then (spread f) = f.then (forget T) := by
  apply Map.ext
  intro X x
  change (spread f).app ((inc S).app x) = T.res some (f.app x)
  rw [inc_app,Map.natural,spread_star]

end Tent

end Barratt.Sym

end

/-! Naturality for path objects, loops and cones. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i k d : ℕ}

def pathMap (f : Map S T) : Map (path S) (path T) where
  app x := f.app x
  base := f.base
  natural g x := f.natural (Option.map g) x

def loopMap (f : Map S T) : Map (loop S) (loop T) where
  app x := ⟨f.app x.1,by
    change T.res some (f.app x.1) = T.pt
    rw [← Map.natural,show S.res some x.1 = S.pt from x.2,Map.base]⟩
  base := Subtype.ext f.base
  natural g x := Subtype.ext (f.natural (Option.map g) x.1)

theorem rest_trace (f : Map S T) (u : Op T) :
    rest (loopMap f) (trace u) = trace (rest f u) := by
  apply op_ext
  intro X x
  rw [eval_rest,eval_trace,eval_trace,eval_rest]; rfl

theorem loopMap_comp (f : Map S T) (g : Map T U) :
    loopMap (f.then g) = (loopMap f).then (loopMap g) := rfl
theorem loopMap_id (S : Obj) : loopMap (ident S) = ident (loop S) := rfl

namespace Tent

def fmap (f : Map S T) : Map (cone S) (cone T) := spread (f.then (star T))

theorem fmap_star (f : Map S T) (x : S.el X) :
    (fmap f).app ((star S).app x) = (star T).app (f.app x) := spread_star _ _

theorem fmap_inc (f : Map S T) : (inc S).then (fmap f) = f.then (inc T) := by
  rw [fmap,spread_inc]
  exact congrArg f.then (foot T)

theorem fmap_comp (f : Map S T) (g : Map T U) :
    fmap (f.then g) = (fmap f).then (fmap g) := by
  apply ext
  intro X x
  rw [fmap_star]
  change _ = (fmap g).app ((fmap f).app ((star S).app x))
  rw [fmap_star,fmap_star]; rfl

variable {u v : Op (cone S)}

theorem test (h : ∀ {X : Type} (x : S.el X),
    eval u ((star S).app x) = eval v ((star S).app x)) : u=v := by
  apply op_ext
  intro X y
  induction y using Quot.inductionOn with
  | h z =>
    change eval u (mk z.1 z.2) = eval v (mk z.1 z.2)
    rw [← present,eval_res,eval_res,h]

theorem test_degree (h : ∀ {X : Type} (x : S.el X),
    Len (n+1) (eval u ((star S).app x))) : Degree n u := by
  intro X y
  induction y using Quot.inductionOn with
  | h z =>
    change Len _ (eval u (mk z.1 z.2))
    rw [← present,eval_res]
    exact (h _).pull _

theorem test_red (h : ∀ {X : Type}, eval u ((star S).app (S.pt (X := X))) = 0) : Reduced u := by
  intro X
  have g : (inc S).app (S.pt (X := X)) = (cone S).pt := Map.base _
  rw [← g,inc_app,eval_res,h,pull_zero]

def edge (v : Op (cone S)) : Op S := rest (star S) (insert v)

theorem eval_edge (v : Op (cone S)) (x : S.el X) :
    eval (edge v) x = pull some (front none (eval v ((star S).app x))) := by
  rw [edge,eval_rest,eval_insert]

theorem diff_edge (v : Op (cone S)) :
    diff (edge v) + edge (diff v) = rest (inc S) v := by
  rw [edge,edge,← rest_diff,← rest_add,diff_insert,rest_rest,foot]

theorem edge_nat (f : Map S T) (v : Op (cone T)) :
    edge (rest (fmap f) v) = rest f (edge v) := by
  apply op_ext; intro X x
  rw [eval_edge,eval_rest,fmap_star,eval_rest,eval_edge]

theorem edge_dim (h : Degree (n+1) v) : Degree n (edge v) := h.insert.rest _
theorem edge_red (h : Reduced v) : Reduced (edge v) := h.insert.rest _
theorem edge_zero : edge (0 : Op (cone S)) = 0 := by rw [edge,insert_zero,rest_zero]
theorem edge_add (u v : Op (cone S)) : edge (u+v) = edge u + edge v := by
  apply op_ext; intro X x
  simp only [eval_add,eval_edge]; rfl

end Tent

end Barratt.Sym

end

/-! Extension of a cochain by zero off the bottom, and contraction
of reduced cocycles at the cone vertex. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Tent
variable {S T U V : Obj} {X Y Z : Type} {n m i k d : ℕ}

variable {u : Op S} {v : Op (cone S)}

def extendLabel (d : Degree n u) (r : Reduced u) : Map S (path (forms n)) where
  app x := ⟨pad (eval u x),pad_len (d x)⟩
  base := by
    intro X
    apply Subtype.ext
    change pad (eval u (S.pt (X := X))) = 0
    rw [r]; funext l; simp [pad]
  natural f x := Subtype.ext (by
    change pad (eval u (S.res f x)) = pull (Option.map f) (pad (eval u x))
    rw [eval_res,pad_nat])

def extend (d : Degree n u) (r : Reduced u) := rest (spread (extendLabel d r)) (free n)
theorem extend_dim (d : Degree n u) (r : Reduced u) : Degree n (extend d r) := (free_dim n).rest _
theorem extend_red (d : Degree n u) (r : Reduced u) : Reduced (extend d r) := (free_red n).rest _

theorem eval_extend (d : Degree n u) (r : Reduced u) (x : S.el X) :
    eval (extend d r) ((star S).app x) = pad (eval u x) := by
  rw [extend,eval_rest,spread_star,eval_free]; rfl

theorem inc_extend (d : Degree n u) (r : Reduced u) :
    rest (inc S) (extend d r) = u := by
  apply op_ext
  intro X x
  rw [eval_rest,inc_app,eval_res,eval_extend,pad_some]

theorem edge_extend (d : Degree n u) (r : Reduced u) : edge (extend d r) = 0 := by
  apply op_ext
  intro X x
  rw [eval_edge,eval_extend,eval_zero]
  funext l; simp [pull_apply,front,pad]

theorem extend_nat (d : Degree n u) (r : Reduced u) (f : Map T S) :
    rest (fmap f) (extend d r) = extend (d.rest f) (r.rest f) := by
  apply test
  intro X x
  rw [eval_rest,fmap_star,eval_extend,eval_extend,eval_rest]

def frontLabel (d : Degree (n+1) v) (r : Reduced v) : Map S (path (forms n)) where
  app x := ⟨front none (eval v ((star S).app x)),(d _).front _⟩
  base := by
    intro X
    apply Subtype.ext
    change front none (eval v ((star S).app (S.pt (X := X)))) = 0
    rw [Map.base]
    change front none (eval v ((cone S).pt (X := Option X))) = 0
    rw [r]; rfl
  natural := by
    intro X Y f x
    apply Subtype.ext
    change front none (eval v ((star S).app (S.res f x))) =
      pull (Option.map f) (front none (eval v ((star S).app x)))
    rw [Map.natural]
    change front none (eval v ((cone S).res (Option.map f) ((star S).app x))) = _
    rw [eval_res,front_pull]; rfl

def contract (d : Degree (n+1) v) (r : Reduced v) := rest (spread (frontLabel d r)) (free n)

theorem contract_dim (d : Degree (n+1) v) (r : Reduced v) :
    Degree n (contract d r) := (free_dim n).rest _
theorem contract_red (d : Degree (n+1) v) (r : Reduced v) :
    Reduced (contract d r) := (free_red n).rest _
theorem eval_contract (d : Degree (n+1) v) (r : Reduced v) (x : S.el X) :
    eval (contract d r) ((star S).app x) = front none (eval v ((star S).app x)) := by
  rw [contract,eval_rest,spread_star,eval_free]; rfl

theorem inc_contract (d : Degree (n+1) v) (r : Reduced v) :
    rest (inc S) (contract d r) = edge v := by
  apply op_ext
  intro X x
  rw [eval_rest,inc_app,eval_res,eval_contract,eval_edge]

theorem contract_diff (h : Cycle (n+1) v) : diff (contract h.dim h.red) = v := by
  apply test
  intro X x
  rw [eval_diff,eval_contract]
  have e := front_d (eval v ((star S).app x)) none
  rw [h.eval_closed] at e
  exact (sub_eq_zero.mp e.symm).symm

end Tent

end Barratt.Sym

end
