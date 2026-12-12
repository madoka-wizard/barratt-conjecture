import Barratt.Sym.Cof.Low

/-! Fixing the distinguished vertex. In the pointed adjunction this
makes the empty simplex unique, including after several iterations. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i k d : ℕ}

def apex (X : Type) : Unit → Option X := fun _ => none
def P (S : Obj) : Obj where
  el X := {x : S.el (Option X) // S.res (apex X) x = S.pt}
  res f x := ⟨S.res (Option.map f) x.1,by
    rw [Obj.res_res]; exact x.2⟩
  pt := ⟨S.pt,S.res_pt _⟩
  res_pt _ := Subtype.ext (S.res_pt _)
  res_id x := Subtype.ext (by change S.res (Option.map id) x.1 = x.1; rw [Option.map_id,Obj.res_id])
  res_res f g x := Subtype.ext (by
    change S.res (Option.map f) (S.res (Option.map g) x.1) = S.res (Option.map _) x.1
    rw [Obj.res_res,Option.map_comp_map])

def pathIn (S : Obj) : Map (P S) (path S) := ⟨fun x => x.1,rfl,fun _ _ => rfl⟩
def endPt (S : Obj) := (pathIn S).then (forget S)

def L (S : Obj) : Obj where
  el X := {x : (P S).el X // (endPt S).app x = S.pt}
  res f x := ⟨(P S).res f x.1,by rw [Map.natural,x.2,Obj.res_pt]⟩
  pt := ⟨(P S).pt,(endPt S).base⟩
  res_pt _ := Subtype.ext ((P S).res_pt _)
  res_id x := Subtype.ext ((P S).res_id _)
  res_res f g x := Subtype.ext ((P S).res_res _ _ _)

def inside (S : Obj) : Map (L S) (P S) := ⟨fun x => x.1,rfl,fun _ _ => rfl⟩
def loopIn (S : Obj) : Map (L S) (loop S) where
  app x := ⟨x.1.1,x.2⟩
  base := rfl
  natural _ _ := rfl

theorem clean_P (S : Obj) : Table.Clean (P S) := by
  intro x
  apply Subtype.ext
  have g : apex (Fin 0) ∘ (fun _ : Option (Fin 0) => ()) = id := by
    funext y; cases y with
    | none => rfl
    | some y => exact Fin.elim0 y
  have e := congrArg (S.res (fun _ : Option (Fin 0) => ())) x.2
  rw [Obj.res_res,g,Obj.res_id,Obj.res_pt] at e
  exact e

theorem clean_L (S : Obj) : Table.Clean (L S) := fun x => Subtype.ext (clean_P S x.1)

theorem FiniteType.P (h : FiniteType S) : FiniteType (Sym.P S) := by
  intro X i
  have := h (Option X)
  exact Finite.of_injective (fun z : (Sym.P S).el X => z.1) Subtype.val_injective

theorem FiniteType.L (h : FiniteType S) : FiniteType (Sym.L S) := by
  intro X i
  have := h.P X
  exact Finite.of_injective (fun z : (Sym.L S).el X => z.1) Subtype.val_injective

def pathOver (f : Map S T) : Map (P S) (P T) where
  app x := ⟨f.app x.1,by rw [← Map.natural,x.2,Map.base]⟩
  base := Subtype.ext f.base
  natural g x := Subtype.ext (f.natural (Option.map g) x.1)

def loopOver (f : Map S T) : Map (L S) (L T) where
  app x := ⟨(pathOver f).app x.1,by
    change T.res some (f.app x.1.1) = T.pt
    rw [← Map.natural,show S.res some x.1.1 = S.pt from x.2,Map.base]⟩
  base := Subtype.ext (pathOver f).base
  natural g x := Subtype.ext ((pathOver f).natural g x.1)

theorem loopOver_comp (f : Map S T) (g : Map T U) :
    loopOver (f.then g) = (loopOver f).then (loopOver g) := rfl

def P.duplicate (S : Obj) : Map (P S) (path (P S)) where
  app x := ⟨S.res merge x.1,by rw [Obj.res_res]; exact x.2⟩
  base := Subtype.ext (S.res_pt _)
  natural f x := Subtype.ext (congrArg (fun z : (path S).el (Option _) => z)
    ((Sym.duplicate S).natural f x.1))

theorem P.acyclic {u : Op (P S)} (e : diff u = 0) : cls u = 0 := by
  apply zero_cls.mpr
  refine ⟨rest (P.duplicate S) (insert u),?_⟩
  have h : (P.duplicate S).then (forget (P S)) = ident (P S) := by
    apply Map.ext
    intro X x
    apply Subtype.ext
    change S.res (Option.map some) (S.res merge x.1) = x.1
    rw [Obj.res_res,show merge ∘ Option.map (@some X) = id by funext a; cases a <;> rfl,Obj.res_id]
  have z := diff_insert u
  rw [e,insert_zero,add_zero] at z
  rw [← rest_diff,z,rest_rest,h,rest_id]


end Barratt.Sym

end

/-! The counit with all distinguished vertices based. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i k d : ℕ}

theorem Table.Clean.empty (h : Table.Clean S) [IsEmpty X] (x : S.el X) : x = S.pt := by
  let f : Fin 0 → X := Fin.elim0
  let g : X → Fin 0 := isEmptyElim
  have e := congrArg (S.res g) (h (S.res f x))
  rw [Obj.res_res,show f ∘ g = id by funext a; exact isEmptyElim a,Obj.res_id,Obj.res_pt] at e
  exact e

theorem Table.Clean.cone (h : Table.Clean S) : Table.Clean (Tent.cone S) := by
  intro x
  induction x using Quot.inductionOn with
  | h z =>
    change Tent.mk z.1 z.2 = Tent.root S _
    rw [h.empty z.2,Tent.mk_root]

theorem Table.Clean.sus (h : Table.Clean S) : Table.Clean (Sym.sus S) := by
  intro x
  induction x using Quot.inductionOn with
  | h z =>
    cases z with
    | inl a => rfl
    | inr a =>
      change (Cof.side (Map.zero S dot)).app a = _
      rw [h.cone a,Map.base]

theorem Table.Clean.susp (h : Table.Clean S) (k : ℕ) : Table.Clean (Sym.susp S k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.sus

def pin (h : Table.Clean S) (f : Map S (loop T)) : Map S (L T) where
  app := fun {X} x => ⟨⟨(f.app x).1,by
    let j : Fin 0 → X := Fin.elim0
    have e : T.res (Option.map j) (f.app x).1 = T.pt := by
      change ((loop T).res j (f.app x)).1 = _
      rw [← Map.natural,h (S.res j x),Map.base]; rfl
    have q := congrArg (T.res (apex (Fin 0))) e
    rw [Obj.res_res,Obj.res_pt] at q
    exact q⟩,(f.app x).2⟩
  base := Subtype.ext (Subtype.ext (congrArg (fun y : (loop T).el _ => y.1) f.base))
  natural g x := Subtype.ext (Subtype.ext (congrArg (fun y : (loop T).el _ => y.1) (f.natural g x)))

theorem unpin (h : Table.Clean S) (f : Map S (loop T)) : (pin h f).then (loopIn T) = f := rfl
theorem loopIn_injective (x y : (L S).el X) (h : (loopIn S).app x = (loopIn S).app y) :
    x = y := Subtype.ext (Subtype.ext (congrArg (fun z : (loop S).el X => z.1) h))

def loops : Obj → ℕ → Obj
  | T, 0 => T
  | T, k+1 => loops (L T) k

def within : {S T : Obj} → Map S T → (k : ℕ) → Map (loops S k) (loops T k)
  | _,_, f, 0 => f
  | _,_, f, k+1 => within (loopOver f) k

theorem within_comp (f : Map S T) (g : Map T U) (k : ℕ) :
    within (f.then g) k = (within f k).then (within g k) := by
  induction k generalizing S T U with
  | zero => rfl
  | succ k ih => exact ih (loopOver f) (loopOver g)

def epsilon : (T : Obj) → (k : ℕ) → Map (susp (loops T k) k) T
  | T, 0 => ident T
  | T, k+1 => Sus.assemble ((epsilon (L T) k).then (loopIn T))

theorem epsilon_nat (f : Map S T) (k : ℕ) :
    (epsilon S k).then f = (suspMap (within f k) k).then (epsilon T k) := by
  induction k generalizing S T with
  | zero => rfl
  | succ k ih =>
    let a := epsilon (L S) k
    let c := epsilon (L T) k
    let r := suspMap (within (loopOver f) k) k
    change (Sus.assemble (a.then (loopIn S))).then f =
      (Sus.map r).then (Sus.assemble (c.then (loopIn T)))
    suffices ∀ g h : Map (sus (susp (loops (L S) k) k)) T,
        Sus.adjunct g = Sus.adjunct h → g=h by
      apply this
      rw [Sus.map_compose,Sus.compose_map,Sus.adjunct_assemble,Sus.adjunct_assemble]
      exact congrArg (fun p => p.then (loopIn T)) (ih (loopOver f))
    intro g h e
    exact (Sus.assemble_adjunct g).symm.trans
      ((congrArg Sus.assemble e).trans (Sus.assemble_adjunct h))

theorem factor (h : Table.Clean S) (k : ℕ) (f : Map (susp S k) T) :
    ∃ a : Map S (loops T k), (suspMap a k).then (epsilon T k) = f := by
  induction k generalizing T with
  | zero => exact ⟨f,rfl⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih (pin (h.susp k) (Sus.adjunct f))
    refine ⟨a,?_⟩
    change (Sus.map (suspMap a k)).then (Sus.assemble ((epsilon (L T) k).then (loopIn T))) = f
    rw [← Sus.assemble_adjunct ((Sus.map _).then _),Sus.compose_map,Sus.adjunct_assemble]
    change Sus.assemble (((suspMap a k).then (epsilon (L T) k)).then (loopIn T)) = f
    rw [ha,unpin,Sus.assemble_adjunct]


end Barratt.Sym

end

/-! A multiplication with a strict left division, without assuming
associativity or commutativity. It induces such operations on pointed paths and loops. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U : Obj} {X Y : Type}

abbrev Binary (S : Obj) := Map (prod S S) S

def bin (f : Binary S) (x y : S.el X) : S.el X := f.app (x,y)

theorem bin_res (f : Binary S) (g : X → Y) (x y : S.el Y) :
    S.res g (bin f x y) = bin f (S.res g x) (S.res g y) := (f.natural g (x,y)).symm

@[simp] theorem bin_pt (f : Binary S) : bin f (S.pt (X := X)) S.pt = S.pt := f.base

def pathBin (f : Binary S) : Binary (P S) where
  app x := ⟨bin f x.1.1 x.2.1,by rw [bin_res,x.1.2,x.2.2,bin_pt]⟩
  base := Subtype.ext (bin_pt f)
  natural g x := Subtype.ext (bin_res f (Option.map g) x.1.1 x.2.1).symm

theorem end_bin (f : Binary S) (x y : (P S).el X) :
    (endPt S).app (bin (pathBin f) x y) = bin f ((endPt S).app x) ((endPt S).app y) :=
  bin_res f some x.1 y.1

def loopBin (f : Binary S) : Binary (L S) where
  app x := ⟨bin (pathBin f) x.1.1 x.2.1,by rw [end_bin,x.1.2,x.2.2,bin_pt]⟩
  base := Subtype.ext (bin_pt (pathBin f))
  natural g x := Subtype.ext (bin_res (pathBin f) g x.1.1 x.2.1).symm

structure Law (S : Obj) where
  plus : Binary S
  sub : Binary S
  unitL : ∀ ⦃X : Type⦄ (y : S.el X), bin plus S.pt y = y
  unitR : ∀ ⦃X : Type⦄ (x : S.el X), bin plus x S.pt = x
  undo : ∀ ⦃X : Type⦄ (x y : S.el X), bin sub x (bin plus x y) = y
  redo : ∀ ⦃X : Type⦄ (x y : S.el X), bin plus x (bin sub x y) = y

namespace Law
variable (a : Law S)

theorem self (x : S.el X) : bin a.sub x x = S.pt := by
  simpa only [a.unitR] using a.undo x S.pt

theorem sub_left (x : S.el X) : bin a.sub S.pt x = x := by
  simpa only [a.unitL] using a.undo S.pt x

def onP (a : Law S) : Law (P S) where
  plus := pathBin a.plus
  sub := pathBin a.sub
  unitL ⦃_⦄ y := Subtype.ext (a.unitL y.1)
  unitR ⦃_⦄ x := Subtype.ext (a.unitR x.1)
  undo ⦃_⦄ x y := Subtype.ext (a.undo x.1 y.1)
  redo ⦃_⦄ x y := Subtype.ext (a.redo x.1 y.1)

def onL (a : Law S) : Law (L S) where
  plus := loopBin a.plus
  sub := loopBin a.sub
  unitL ⦃_⦄ y := Subtype.ext (a.onP.unitL y.1)
  unitR ⦃_⦄ x := Subtype.ext (a.onP.unitR x.1)
  undo ⦃_⦄ x y := Subtype.ext (a.onP.undo x.1 y.1)
  redo ⦃_⦄ x y := Subtype.ext (a.onP.redo x.1 y.1)

theorem end_plus (x y : (P S).el X) :
    (endPt S).app (bin a.onP.plus x y) = bin a.plus ((endPt S).app x) ((endPt S).app y) :=
  end_bin a.plus x y

theorem end_sub (x y : (P S).el X) :
    (endPt S).app (bin a.onP.sub x y) = bin a.sub ((endPt S).app x) ((endPt S).app y) :=
  end_bin a.sub x y

end Law

end Barratt.Sym

end
