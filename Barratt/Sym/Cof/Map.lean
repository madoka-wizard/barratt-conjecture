import Barratt.Sym.Tent

/-! Mapping cones of pointed maps of tuple objects and their
strict universal property for both maps and cochains. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Cof
open Tent
variable {S T U V : Obj} {X Y Z : Type} {n m i k d : ℕ}
variable {f : Map S T}

abbrev Source (S T : Obj) (X : Type) := T.el X ⊕ (cone S).el X

inductive Rel (f : Map S T) (X : Type) : Source S T X → Source S T X → Prop
  | join (x : S.el X) : Rel f X (.inl (f.app x)) (.inr ((inc S).app x))

def act (f : Map S T) (g : X → Y) : Quot (Rel f Y) → Quot (Rel f X) :=
  Quot.lift (fun z => Quot.mk _ (Sum.map (T.res g) ((cone S).res g) z)) (by
    rintro _ _ ⟨x⟩
    simp only [Sum.map_inl,Sum.map_inr,← Map.natural]
    exact Quot.sound (.join _))

def obj (f : Map S T) : Obj where
  el X := Quot (Rel f X)
  res := act f
  pt := Quot.mk _ (.inl T.pt)
  res_pt := by
    intro X Y g
    change Quot.mk (Rel f X) (.inl (T.res g T.pt)) = _
    rw [Obj.res_pt]
  res_id := by
    intro X x
    induction x using Quot.inductionOn with
    | h z =>
      change Quot.mk _ (Sum.map (T.res id) ((cone S).res id) z) = Quot.mk _ z
      cases z <;> simp
  res_res := by
    intro X Y Z g k x
    induction x using Quot.inductionOn with
    | h z =>
      change Quot.mk _ (Sum.map (T.res g) ((cone S).res g)
        (Sum.map (T.res k) ((cone S).res k) z)) =
        Quot.mk _ (Sum.map (T.res (k ∘ g)) ((cone S).res (k ∘ g)) z)
      cases z <;> simp [Obj.res_res]

def base (f : Map S T) : Map T (obj f) where
  app x := Quot.mk _ (.inl x)
  base := rfl
  natural _ _ := rfl

def side (f : Map S T) : Map (cone S) (obj f) where
  app x := Quot.mk _ (.inr x)
  base := by
    intro X
    have e := Quot.sound (Rel.join (f := f) (S.pt (X := X)))
    rw [Map.base,Map.base] at e
    exact e.symm
  natural _ _ := rfl

theorem join (f : Map S T) : f.then (base f) = (inc S).then (side f) :=
  Map.ext fun x => Quot.sound (.join x)

def paste (p : Map T U) (q : Map (cone S) U) (h : f.then p = (inc S).then q) :
    Map (obj f) U where
  app := Quot.lift (Sum.elim p.app q.app) (by
    rintro _ _ ⟨x⟩
    exact congrArg (fun r => r.app x) h)
  base := p.base
  natural := by
    intro X Y g y
    induction y using Quot.inductionOn with
    | h z =>
      cases z with
      | inl a => exact p.natural g a
      | inr a => exact q.natural g a

theorem paste_base (p : Map T U) (q : Map (cone S) U) (h : f.then p = (inc S).then q) :
    (base f).then (paste p q h) = p := rfl
theorem paste_side (p : Map T U) (q : Map (cone S) U) (h : f.then p = (inc S).then q) :
    (side f).then (paste p q h) = q := rfl

theorem ext {p q : Map (obj f) U} (h : (base f).then p = (base f).then q)
    (g : (side f).then p = (side f).then q) : p=q := by
  apply Map.ext
  intro X x
  induction x using Quot.inductionOn with
  | h z =>
    cases z with
    | inl a => exact congrArg (fun r => r.app a) h
    | inr a => exact congrArg (fun r => r.app a) g

def bind (u : Op T) (v : Op (cone S)) (h : rest f u = rest (inc S) v) : Op (obj f) :=
  fun n => Quot.lift (Sum.elim (u n) (v n)) (by
    rintro _ _ ⟨x⟩
    exact congrFun (congrFun h n) x)

theorem bind_base (u : Op T) (v : Op (cone S)) (h : rest f u = rest (inc S) v) :
    rest (base f) (bind u v h) = u := rfl
theorem bind_side (u : Op T) (v : Op (cone S)) (h : rest f u = rest (inc S) v) :
    rest (side f) (bind u v h) = v := rfl

theorem op_eq {u v : Op (obj f)} (h : rest (base f) u = rest (base f) v)
    (g : rest (side f) u = rest (side f) v) : u=v := by
  funext n x
  induction x using Quot.inductionOn with
  | h z =>
    cases z with
    | inl a => exact congrFun (congrFun h n) a
    | inr a => exact congrFun (congrFun g n) a

theorem dim {u : Op (obj f)} (h : Degree n (rest (base f) u))
    (g : Degree n (rest (side f) u)) : Degree n u := by
  intro X x
  induction x using Quot.inductionOn with
  | h z =>
    cases z with
    | inl a => have r := h a; rw [eval_rest] at r; exact r
    | inr a => have r := g a; rw [eval_rest] at r; exact r

theorem red {u : Op (obj f)} (h : Reduced (rest (base f) u)) : Reduced u := by
  intro X
  have g := h (X := X)
  rwa [eval_rest,Map.base] at g

end Cof

end Barratt.Sym

end

/-! Mapping cone cochains in two coordinates. The second coordinate
drops the distinguished cone vertex. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Cof
open Tent
variable {S T U V : Obj} {X Y Z : Type} {n m i k d : ℕ}
variable {f : Map S T}

variable {u v : Op (obj f)} {x : Op T} {y : Op S}

def fst (u : Op (obj f)) := rest (base f) u
def snd (u : Op (obj f)) := Tent.edge (rest (side f) u)

theorem snd_dim (h : Degree (n+1) u) : Degree n (snd u) := edge_dim (h.rest _)
theorem snd_red (h : Reduced u) : Reduced (snd u) := edge_red (h.rest _)
theorem fst_cycle (h : Cycle n u) : Cycle n (fst u) := h.rest _
theorem fst_diff (u : Op (obj f)) : fst (diff u) = diff (fst u) := rest_diff _ _
theorem snd_diff (u : Op (obj f)) :
    diff (snd u) + snd (diff u) = rest f (fst u) := by
  rw [snd,snd,rest_diff,diff_edge,rest_rest,← join]; rfl

theorem fst_add (u v : Op (obj f)) : fst (u+v) = fst u + fst v := rfl
theorem snd_add (u v : Op (obj f)) : snd (u+v) = snd u + snd v := edge_add ..
theorem snd_zero : snd (0 : Op (obj f)) = 0 := edge_zero

theorem differential (h : Cycle n u) : diff (snd u) = rest f (fst u) := by
  have t := snd_diff u
  rwa [h.closed,snd_zero,add_zero] at t

def pair (f : Map S T) {x : Op T} {y : Op S} (_ : Cycle (n+1) x)
    (d : Degree n y) (r : Reduced y) (e : rest f x = diff y) : Op (obj f) :=
  bind (f := f) x (diff (extend d r)) (by rw [rest_diff,inc_extend,e])

theorem fst_pair (h : Cycle (n+1) x) (d : Degree n y) (r : Reduced y)
    (e : rest f x = diff y) : fst (pair f h d r e) = x := rfl
theorem snd_pair (h : Cycle (n+1) x) (d : Degree n y) (r : Reduced y)
    (e : rest f x = diff y) : snd (pair f h d r e) = y := by
  change Tent.edge (diff (extend d r)) = _
  have g := diff_edge (extend d r)
  rwa [edge_extend,diff_zero,zero_add,inc_extend] at g

theorem pair_cycle (h : Cycle (n+1) x) (d : Degree n y) (r : Reduced y)
    (e : rest f x = diff y) : Cycle (n+1) (pair f h d r e) := by
  refine ⟨dim h.dim (extend_dim d r).diff,red h.red,op_eq ?_ ?_⟩
  · rw [rest_diff,rest_zero]
    exact h.closed
  rw [rest_diff,rest_zero]
  exact diff_diff _

theorem exact_iff (h : Cycle (n+1+1) u) : cls u = 0 ↔
    ∃ a : Op T, Degree (n+1) a ∧ Reduced a ∧ diff a = fst u ∧ cls (snd u) = cls (rest f a) := by
  constructor
  · intro hu
    obtain ⟨w,d,r,e⟩ := primitive h.dim h.red hu
    refine ⟨fst w,d.rest _,r.rest _,by rw [← fst_diff,e],?_⟩
    rw [← snd_diff,e,map_add,cls_diff,zero_add]
  rintro ⟨a,d,r,e,q⟩
  obtain ⟨b,db,rb,hb⟩ := primitive ((snd_dim h.dim).add (d.rest f))
    ((snd_red h.red).add (r.rest f)) (by rw [map_add,q,add_self])
  let g := h.rest (side f)
  let c := Tent.contract g.dim g.red + diff (extend db rb)
  have hc : rest f a = rest (inc S) c := by
    rw [show c = Tent.contract g.dim g.red + diff (extend db rb) from rfl,rest_add,
      inc_contract,rest_diff,inc_extend,hb]
    change _ = snd u + (snd u + _)
    rw [← add_assoc,cancel,zero_add]
  apply zero_cls.mpr
  refine ⟨bind a c hc,op_eq ?_ ?_⟩
  · rw [rest_diff,bind_base,e]; rfl
  rw [rest_diff,bind_side]
  unfold c
  rw [diff_add,contract_diff g,diff_diff,add_zero]

theorem same_pair (h : Cycle (n+1+1) u) (g : Cycle (n+1+1) v)
    (p : fst u = fst v) (q : cls (snd u) = cls (snd v)) : cls u = cls v := by
  rw [← rev_add,← map_add,exact_iff (h.add g)]
  refine ⟨0,Degree.zero ..,Reduced.zero _,?_,?_⟩
  · rw [diff_zero,fst_add,p,cancel]
  rw [snd_add,map_add,q,add_self,rest_zero,map_zero]

end Cof

end Barratt.Sym

end

/-! A commutative square of attaching maps induces a map of cones. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Cof
open Tent
variable {S T U V : Obj} {X Y Z : Type} {n m i k d : ℕ}
variable {f : Map S T}

variable {g : Map U V} {a : Map S U} {c : Map T V}

def induced (h : f.then c = a.then g) : Map (obj f) (obj g) :=
  paste (c.then (base g)) ((Tent.fmap a).then (side g)) (by
    change (f.then c).then (base g) = ((inc S).then (Tent.fmap a)).then (side g)
    rw [h,fmap_inc]
    exact congrArg a.then (join g))

theorem induced_base (h : f.then c = a.then g) :
    (base f).then (induced h) = c.then (base g) := rfl
theorem induced_side (h : f.then c = a.then g) :
    (side f).then (induced h) = (Tent.fmap a).then (side g) := rfl

theorem fst_induced (h : f.then c = a.then g) (u : Op (obj g)) :
    fst (rest (induced h) u) = rest c (fst u) := rfl
theorem snd_induced (h : f.then c = a.then g) (u : Op (obj g)) :
    snd (rest (induced h) u) = rest a (snd u) := edge_nat a (rest (side g) u)

theorem fst_square (u : Op (obj f)) (n i : ℕ) :
    fst (square n i u) = square n i (fst u) := rest_square _ _ _ _

theorem snd_off {u : Op (obj f)} (h : fst u = 0) (x : S.el X) :
    pull some (eval (rest (side f) u) ((star S).app x)) = 0 := by
  rw [← eval_res,← inc_app,← eval_rest,rest_rest,← join]
  change eval (rest f (fst u)) x = 0
  rw [h,rest_zero,eval_zero]

theorem snd_mult {v : Op (obj f)} (h : fst v = 0) (u : Op (obj f)) (i : ℕ) :
    snd (mult (i+1) u v) = mult i (snd v) (snd u) := by
  apply op_ext
  intro X x
  unfold snd
  rw [eval_edge,rest_mult,eval_mult,front_higher,pull_add,pull_higher,pull_higher,
    snd_off h x,higher_right_zero,add_zero,eval_mult,eval_edge,eval_edge]

theorem snd_cup {v u : Op (obj f)} (e : Degree (n+1) u) (h : fst v = 0) :
    snd (mult 0 u v) = 0 := by
  apply op_ext
  intro X x
  rw [snd,eval_edge,rest_mult,eval_mult,higher_zero,front_cup,
    e.rest (side f) _ [none] (by simp),scale_zero,zero_add,pull_cup,snd_off h x,
    cup_zero,eval_zero]

theorem snd_square {u : Op (obj f)} (d : Degree (n+1) u) (h : fst u = 0) (i : ℕ) :
    snd (square (n+1) i u) = square n i (snd u) := by
  by_cases e : i ≤ n
  · rw [square_eq (show i ≤ n+1 by omega),square_eq e,
      show n+1-i=n-i+1 by omega,snd_mult h]
  have z : square n i (snd u) = 0 := by
    apply op_ext; intro X x
    rw [eval_square,sq_unstable (by omega),eval_zero]
  rw [z]
  by_cases q : i = n+1
  · subst i; rw [square_eq le_rfl,Nat.sub_self,snd_cup d h]
  have t : square (n+1) i u = 0 := by
    apply op_ext; intro X x
    rw [eval_square,sq_unstable (by omega),eval_zero]
  rw [t,snd_zero]

end Cof

end Barratt.Sym

end
