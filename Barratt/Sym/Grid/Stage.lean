import Barratt.Sym.FormsStage

/-! Products of a finite, non-uniform family of pointed objects. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


namespace Grid
variable {ι : Type} {A : ι → Obj}

def obj (A : ι → Obj) : Obj where
  el X := ∀ i, (A i).el X
  pt := fun i => (A i).pt
  res f x := fun i => (A i).res f (x i)
  res_pt _ := funext (fun i => (A i).res_pt _)
  res_id _ := funext (fun i => (A i).res_id _)
  res_res _ _ _ := funext (fun i => (A i).res_res _ _ _)

def atIndex (A : ι → Obj) (i : ι) : Map (obj A) (A i) :=
  ⟨fun x => x i,rfl,fun _ _ => rfl⟩

def assemble (a : ∀ i, Map S (A i)) : Map S (obj A) where
  app x := fun i => (a i).app x
  base := funext (fun i => (a i).base)
  natural f x := funext (fun i => (a i).natural f x)

theorem at_assemble (a : ∀ i, Map S (A i)) (i : ι) :
    (assemble a).then (atIndex A i) = a i := rfl

theorem eq {f g : Map S (obj A)} (h : ∀ i, f.then (atIndex A i) = g.then (atIndex A i)) :
    f=g := Map.ext (fun x => funext (fun i => congrArg (fun t => t.app x) (h i)))

theorem clean (h : ∀ i, Table.Clean (A i)) : Table.Clean (obj A) :=
  fun x => funext (fun i => h i (x i))

theorem finite [Finite ι] (h : ∀ i, FiniteType (A i)) : FiniteType (obj A) := by
  intro X i
  letI : ∀ j, Finite ((A j).el X) := fun j => h j X
  change Finite (∀ j, (A j).el X)
  infer_instance

open Classical

def put (A : ι → Obj) (i : ι) : Map (A i) (obj A) :=
  assemble (Function.update (fun j => Map.zero (A i) (A j)) i (ident (A i)))

theorem put_self (A : ι → Obj) (i : ι) :
    (put A i).then (atIndex A i) = ident _ := by
  rw [put,at_assemble,Function.update_self]

theorem put_ne (A : ι → Obj) {i j : ι} (h : j ≠ i) :
    (put A i).then (atIndex A j) = Map.zero _ _ := by
  rw [put,at_assemble,Function.update_of_ne h]

def mask (A : ι → Obj) (s : Finset ι) : Map (obj A) (obj A) :=
  assemble (fun j => if j ∈ s then atIndex A j else Map.zero _ _)

def join (A : ι → Obj) (i : ι) : Map (prod (obj A) (A i)) (obj A) :=
  assemble (Function.update (fun j => (left (obj A) (A i)).then (atIndex A j))
    i (right (obj A) (A i)))

theorem join_self (A : ι → Obj) (i : ι) :
    (join A i).then (atIndex A i) = right _ _ := by
  rw [join,at_assemble,Function.update_self]

theorem join_ne (A : ι → Obj) {i j : ι} (h : j ≠ i) :
    (join A i).then (atIndex A j) = (left _ _).then (atIndex A j) := by
  rw [join,at_assemble,Function.update_of_ne h]

theorem comp (f : Map S T) (g : Map T U) (h : Map U V) :
    (f.then g).then h = f.then (g.then h) := rfl

theorem join_other (A : ι → Obj) (i : ι) :
    (other _ _).then (join A i) = put A i := by
  apply eq
  intro j
  by_cases e : j=i
  · subst j; rw [comp,join_self,put_self]; rfl
  · rw [comp,join_ne _ e,put_ne _ e]; rfl

theorem join_axis (A : ι → Obj) (i : ι) {s : Finset ι} (hi : i ∉ s) :
    (mask A s).then ((axis _ _).then (join A i)) = mask A s := by
  apply eq
  intro j
  rw [comp,comp (axis _ _)]
  by_cases e : j=i
  · subst j; rw [join_self,mask,at_assemble,if_neg hi]; rfl
  · rw [join_ne _ e]; rfl

theorem join_mask (A : ι → Obj) (i : ι) (s : Finset ι) :
    ((mask A s).pair (atIndex A i)).then (join A i) = mask A (Insert.insert i s) := by
  apply eq
  intro j
  rw [comp]
  by_cases e : j=i
  · subst j; rw [join_self,mask,mask,at_assemble,if_pos (Finset.mem_insert_self _ _)]; rfl
  · rw [join_ne _ e]
    change (mask A s).then (atIndex A j) = _
    simp only [mask,at_assemble,Finset.mem_insert,or_iff_right e]

end Grid

end Barratt.Sym

end

/-! In the linear range a class on a finite product is determined by
its restrictions to the individual factors, with explicit inverse. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


namespace Grid
variable {ι : Type} {A : ι → Obj}

variable (c : ∀ i, Table.Clean (A i)) (f : ∀ i, FiniteType (A i)) (b : ∀ i, Starts (A i) d)
variable {u : Op (obj A)}

open Classical

include c f b in
theorem mask_add (g : Starts (obj A) p) (h : Cycle r u) (l : r < p+d)
    (i : ι) {s : Finset ι} (hi : i ∉ s) :
    cls (rest (mask A (Insert.insert i s)) u) = cls (rest (mask A s) u) +
      cls (rest (atIndex A i) (rest (put A i) u)) := by
  have E := Q.low_split (clean c) (c i) (f i) g (b i) (h.rest (join A i)) l
  let t := (mask A s).pair (atIndex A i)
  have F := congrArg (res t) E
  rw [res_cls,res_cls,rest_add,map_add,rest_rest,rest_rest t (left _ _),
    rest_rest t (right _ _)] at F
  change cls (rest (((mask A s).pair (atIndex A i)).then (join A i)) u) =
    cls (rest (mask A s) (rest (axis _ _) (rest (join A i) u))) +
    cls (rest (atIndex A i) (rest (other _ _) (rest (join A i) u))) at F
  rwa [join_mask,rest_rest (axis _ _),rest_rest (other _ _),rest_rest (mask _ _),
    join_axis _ _ hi,join_other] at F

include c f b in
theorem mask_sum (g : Starts (obj A) p) (h : Cycle r u) (l : r < p+d) (s : Finset ι) :
    cls (rest (mask A s) u) = ∑ i ∈ s, cls (rest (atIndex A i) (rest (put A i) u)) := by
  induction s using Finset.induction_on with
  | empty =>
    have E : mask A ∅ = Map.zero _ _ := by
      apply eq; intro i
      rw [mask,at_assemble,if_neg (Finset.notMem_empty i)]; rfl
    rw [E,h.red.zero_map,map_zero,Finset.sum_empty]
  | @insert i s hi ih => rw [mask_add c f b g h l i hi,ih,Finset.sum_insert hi,add_comm]

include c f b in
theorem total [Fintype ι] (g : Starts (obj A) p) (h : Cycle r u) (l : r < p+d) :
    cls u = ∑ i, cls (rest (atIndex A i) (rest (put A i) u)) := by
  have E : mask A Finset.univ = ident _ := by
    apply eq; intro i
    rw [mask,at_assemble,if_pos (Finset.mem_univ i)]; rfl
  have H := mask_sum c f b g h l Finset.univ
  rwa [E,rest_id] at H

include c f b in
theorem starts [Finite ι] : Starts (obj A) d := by
  intro i u l h
  letI := Fintype.ofFinite ι
  have g : Starts (obj A) 0 := fun {_ _} e => (Nat.not_lt_zero _ e).elim
  rw [total c f b g h (by omega)]
  apply Finset.sum_eq_zero
  intro j _
  rw [← res_cls,b j l (h.rest _),map_zero]

include c f b in
theorem linear [Fintype ι] (h : Cycle r u) (l : r < 2*d) :
    cls u = ∑ i, cls (rest (atIndex A i) (rest (put A i) u)) :=
  total c f b (starts c f b) h (by omega)

include c f b in
theorem detects [Finite ι] {v : Op (obj A)} (h : Cycle r u) (g : Cycle r v) (l : r < 2*d)
    (e : ∀ i, cls (rest (put A i) u) = cls (rest (put A i) v)) : cls u = cls v := by
  letI := Fintype.ofFinite ι
  rw [linear c f b h l,linear c f b g l]
  exact Finset.sum_congr rfl fun i _ => congrArg (res (atIndex A i)) (e i)

end Grid

end Barratt.Sym

end

/-! Products of high stages, including contractible cochain parameters. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


namespace Grid
variable {ι : Type} {A : ι → Obj}

variable (a : ∀ i, Law (A i))

def mul : Binary (obj A) where
  app x := fun i => bin (a i).plus (x.1 i) (x.2 i)
  base := funext (fun _ => bin_pt _)
  natural f x := funext (fun i => (bin_res (a i).plus f (x.1 i) (x.2 i)).symm)

def sub : Binary (obj A) where
  app x := fun i => bin (a i).sub (x.1 i) (x.2 i)
  base := funext (fun _ => bin_pt _)
  natural f x := funext (fun i => (bin_res (a i).sub f (x.1 i) (x.2 i)).symm)

def law : Law (obj A) where
  plus := mul a
  sub := sub a
  unitL ⦃_⦄ x := funext (fun i => (a i).unitL (x i))
  unitR ⦃_⦄ x := funext (fun i => (a i).unitR (x i))
  undo ⦃_⦄ x y := funext (fun i => (a i).undo (x i) (y i))
  redo ⦃_⦄ x y := funext (fun i => (a i).redo (x i) (y i))

theorem flexible (h : ∀ i, Flexible (A i) d) : Flexible (obj A) d := by
  intro B C j b c hj hb hc f
  choose v ev using fun i => h i j b c hj hb hc (f.then (atIndex A i))
  exact ⟨assemble v,eq (fun i => ev i)⟩

def stages [Finite ι] (g : ∀ i, Flexible (A i) (k+1)) (h : ∀ i, FiniteType (A i))
    (c : ∀ i, Table.Clean (A i)) (b : ∀ i, Starts (A i) (d+k)) : Stages (obj A) k d :=
  (flexible g).stages (law a) (finite h) (clean c) (starts c h b)

abbrev Params (p : ι → ℕ) := obj (fun i => forms (p i))

def params [Finite ι] (p : ι → ℕ) (k d : ℕ) : Stages (Params p) k d :=
  stages (fun i => formsLaw (p i)) (fun i => flexible_forms (p i) _)
    (fun i => finite_forms (p i)) (fun i => clean_forms (p i)) (fun i => Theta.forms_starts (p i) _)

end Grid

end Barratt.Sym

end
