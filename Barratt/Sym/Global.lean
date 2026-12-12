import Barratt.Sym.Comparison

/-! Pullbacks along maps of symmetric simplicial objects. Only
surjectivity on individual vertices is needed to choose a base. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T P U : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {u v w : Row L S} {x y : Op S}

variable {B E : Obj}

def Map.raw (f : Map S T) : Raw S T := ⟨f.app,f.natural⟩
def Raw.then (f : Raw S T) (g : Raw T U) : Raw S U where
  app x := g.app (f.app x)
  natural _ _ := by rw [Raw.natural,Raw.natural]

theorem Raw.ext {f g : Raw S T} (h : ∀ {X : Type} (x : S.el X), f.app x = g.app x) :
    f = g := by
  cases f; cases g
  congr 1; funext X x; exact h x

theorem Raw.pre_pre (f : Raw U T) (g : Raw T S) (x : Op S) :
    f.pre (g.pre x) = (f.then g).pre x := rfl
@[simp] theorem Raw.pre_id (x : Op S) : (ident S).raw.pre x = x := rfl

structure Cover (E B : Obj) where
  map : Raw E B
  onto : Function.Surjective (map.app (X := Unit))

namespace Cover
variable (p : Cover E B) (f : Raw S B)
abbrev At (X : Type) := {z : S.el X × E.el X // f.app z.1 = p.map.app z.2}

def base : E.el Unit := Classical.choose (p.onto (f.app S.pt))
theorem base_eq : p.map.app (p.base f) = f.app S.pt := Classical.choose_spec (p.onto (f.app S.pt))

def pullback : Obj where
  el := p.At f
  res k z := ⟨(S.res k z.1.1,E.res k z.1.2),by
    simp only [f.natural,p.map.natural,z.2]⟩
  pt := ⟨(S.pt,E.res (fun _ => ()) (p.base f)),by
    simp only [p.map.natural,base_eq,← f.natural,S.res_pt]⟩
  res_pt _ := Subtype.ext (Prod.ext (S.res_pt _) (E.res_res _ _ _))
  res_id _ := Subtype.ext (Prod.ext (S.res_id _) (E.res_id _))
  res_res _ _ _ := Subtype.ext (Prod.ext (S.res_res _ _ _) (E.res_res _ _ _))

def down : Raw (p.pullback f) S := ⟨fun z => z.1.1,fun _ _ => rfl⟩
def across : Raw (p.pullback f) E := ⟨fun z => z.1.2,fun _ _ => rfl⟩

theorem comm : (p.down f).then f = (p.across f).then p.map := Raw.ext (fun x => x.2)
theorem pull_ext {z z' : (p.pullback f).el X} (h : (p.down f).app z = (p.down f).app z')
    (g : (p.across f).app z = (p.across f).app z') : z = z' := Subtype.ext (Prod.ext h g)

end Cover

structure Over {S T B : Obj} (f : Raw S B) (g : Raw T B) where
  map : Raw S T
  eq : map.then g = f

namespace Over
variable {f : Raw S B} {g : Raw T B} {r : Raw U B}
def «then» (a : Over f g) (b : Over g r) : Over f r :=
  ⟨a.map.then b.map,by change a.map.then (b.map.then r) = f; rw [b.eq,a.eq]⟩

theorem at_label (a : Over f g) (x : S.el X) : g.app (a.map.app x) = f.app x :=
  congrArg (fun z : Raw S B => z.app x) a.eq

def up (a : Over f g) (p : Cover E B) : Raw (p.pullback f) (p.pullback g) where
  app z := ⟨(a.map.app z.1.1,z.1.2),(a.at_label _).trans z.2⟩
  natural k z := Subtype.ext (Prod.ext (a.map.natural k z.1.1) rfl)

theorem up_then (a : Over f g) (b : Over g r) (p : Cover E B) :
    (a.then b).up p = (a.up p).then (b.up p) := rfl

def point (f : Raw S B) (a : X) (x : S.el X) : Over (label a (f.app x)) f :=
  ⟨label a x,Raw.ext fun y => f.natural y x⟩
end Over

end Barratt.Sym

end

/-! A finite sequence of chosen transgressions. Its iterated
cone and the comparison are natural under base change. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U B E P : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {p : Cover E B} {f : Raw S B} {g : Raw T B} {r : Raw U B}

structure Gen {E B : Obj} (p : Cover E B) where
  wt : ℕ
  datum : Datum B wt
  witness : Witness p.map datum

def Gen.trans (c : Gen p) (f : Raw S B) :
    Witness (p.down f) (c.datum.pre f) where
  y := (p.across f).pre c.witness.y
  dim := c.witness.dim.pre _
  boundary := by
    rw [← Raw.pre_diff,c.witness.boundary,Raw.pre_pre,← p.comm]
    rfl

abbrev Seq {E B : Obj} (p : Cover E B) := List (Gen p)

namespace Seq
def shp : Seq p → Shape
  | [] => origin
  | c::l => (shp l).more c.wt

def tower (f : Raw S B) : (l : Seq p) → DG (shp l) S
  | [] => plain S
  | c::l => (tower f l).more (c.datum.pre f)

def see (f : Raw S B) : (l : Seq p) → Link (tower f l) (p.down f)
  | [] => start (p.down f)
  | c::l => (see f l).more (c.trans f)

theorem pre_gen (a : Over f g) (c : Gen p) :
    a.map.pre (c.datum.pre g).x = (c.datum.pre f).x := by
  change a.map.pre (g.pre c.datum.x) = f.pre c.datum.x
  rw [Raw.pre_pre,a.eq]

theorem pre_d (a : Over f g) (l : Seq p) (z : Row (shp l) T) :
    rpre a.map ((tower g l).D z) = (tower f l).D (rpre a.map z) := by
  induction l with
  | nil => exact funext fun _ => a.map.pre_diff _
  | cons c l ih =>
    change Row ((shp l).more c.wt) T at z
    change rpre _ (((tower g l).more (c.datum.pre g)).D z) =
      ((tower f l).more (c.datum.pre f)).D (rpre _ z)
    apply join_ext
    · simp only [DG.more_D,lo_pre,hi_pre,lo_join,DG.action,rpre_add,ih,rpre_rt,rpre_ht,pre_gen]
    · simp only [DG.more_D,lo_pre,hi_pre,hi_join,ih]

theorem pre_j (a : Over f g) (l : Seq p) (z : Row (shp l) T) :
    (a.up p).pre ((see g l).J z) = (see f l).J (rpre a.map z) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    change Row ((shp l).more c.wt) T at z
    change (a.up p).pre (((see g l).more (c.trans g)).J z) =
      ((see f l).more (c.trans f)).J (rpre _ z)
    have hh : (a.up p).pre ((p.down g).pre (c.datum.pre g).x) =
        (p.down f).pre (c.datum.pre f).x := by
      rw [← pre_gen a c]; rfl
    have hy : (a.up p).pre (c.trans g).y = (c.trans f).y := rfl
    simp only [Link.more_J,lo_pre,hi_pre,Link.extend,Raw.pre_add,Raw.pre_mult,ih,rpre_ht,
      pre_gen,hh,hy]

end Seq

end Barratt.Sym

end

/-! A race on a pullback is determined by its restrictions
to the models lying over the labelled simplices of the base. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U B E P : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {p : Cover E B} {f : Raw S B} {g : Raw T B} {r : Raw U B}

namespace Seq
open Link

abbrev R (l : Seq p) (f : Raw S B) := Race (shp l) S (p.pullback f)

def change (l : Seq p) (a : Over f g) (z : R l g) : R l f :=
  ((a.up p).pre z.1,rpre a.map z.2)

variable {l : Seq p}

theorem change_add (a : Over f g) (z y : R l g) :
    change l a (z+y) = change l a z + change l a y := rfl
@[simp] theorem change_zero (a : Over f g) : change l a 0 = 0 := rfl

theorem change_good {z : R l g} (h : Good n z) (a : Over f g) : Good n (change l a z) :=
  ⟨h.fst.pre _,h.snd.rpre _⟩

theorem change_step (a : Over f g) (z : R l g) :
    change l a ((see g l).step z) = (see f l).step (change l a z) := by
  refine Prod.ext ?_ (pre_d a l z.2)
  simp only [change,Link.step,Raw.pre_add,Raw.pre_diff,pre_j]

theorem change_then (a : Over f g) (b : Over g r) (z : R l r) :
    change l a (change l b z) = change l (a.then b) z := rfl

def vertex (a : X) (x : (p.pullback f).el X) :
    (p.pullback (label a (f.app x.1.1))).el X :=
  ⟨(id,x.1.2),(label_id a _).trans x.2⟩

theorem vertex_up (a : X) (x : (p.pullback f).el X) :
    ((Over.point f a x.1.1).up p).app (vertex a x) = x :=
  Subtype.ext (Prod.ext (label_id a _) rfl)

theorem detect {z y : R l f} (h : Good n z) (q : Good n y)
    (e : ∀ {i : ℕ} (a : Fin i) (x : S.el (Fin i)),
      change l (Over.point f a x) z = change l (Over.point f a x) y) : z = y := by
  apply Prod.ext
  · funext i x
    cases i with
    | zero => rw [h.fst 0 (Or.inl rfl),q.fst 0 (Or.inl rfl)]
    | succ i =>
      have t := congrArg (fun r => r.1 (i+1) (vertex 0 x)) (e 0 x.1.1)
      change z.1 _ (((Over.point f 0 x.1.1).up p).app (vertex 0 x)) =
        y.1 _ (((Over.point f 0 x.1.1).up p).app (vertex 0 x)) at t
      rwa [vertex_up] at t
  · funext a i x
    cases i with
    | zero => rw [h.snd a 0 (Or.inl rfl),q.snd a 0 (Or.inl rfl)]
    | succ i =>
      have t := congrArg (fun r => r.2 a (i+1) id) (e 0 x)
      change z.2 a (i+1) ((label 0 x).app id) = y.2 a (i+1) ((label 0 x).app id) at t
      rwa [label_id] at t

end Seq

end Barratt.Sym

end

/-! Linear lifts on pullbacks. These are allowed to depend on
the actual simplex of the base. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U B E P : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {p : Cover E B} {f : Raw S B} {g : Raw T B} {r : Raw U B}

namespace Seq
open Link

structure Solver (l : Seq p) (n : ℕ) where
  act : {S : Obj} → (f : Raw S B) → R l f → R l f
  add : ∀ {S : Obj} (f : Raw S B) (z y : R l f), act f (z+y) = act f z + act f y
  fits : ∀ {S : Obj} (f : Raw S B) (z : R l f), Good (n-1) (act f z)
  low : ∀ {S : Obj} (f : Raw S B) (z : R l f), Good n ((see f l).step (act f z))
  pre : ∀ {S T : Obj} {f : Raw S B} {g : Raw T B} (a : Over f g) (z : R l g),
    act f (change l a z) = change l a (act g z)
  solve : ∀ {S : Obj} (f : Raw S B) (z : R l f), Good n z → (see f l).step z = 0 →
    (see f l).step (act f z) = z

def Local (l : Seq p) (n : ℕ) :=
  ∀ (i : ℕ) (a : Fin i) (x : B.el (Fin i)), (see (label a x) l).Bound n

variable {l : Seq p}

theorem Solver.zero (h : Local l 0) : Nonempty (Solver l 0) := by
  refine ⟨⟨fun _ _ => 0,fun _ _ _ => (zero_add _).symm,fun _ _ => Good.zero _ _ _ _,
    fun _ _ => by rw [step_zero]; exact Good.zero _ _ _ _,fun _ _ => rfl,?_⟩⟩
  intro S f z g e
  rw [step_zero]; symm
  apply detect g (Good.zero _ _ _ _)
  intro i a x
  rw [change_zero]
  exact (h i a _ _ (change_good g _) (by rw [← change_step,e,change_zero])).1 rfl

structure Trial (l : Seq p) (n : ℕ) (f : Raw S B) where
  act : R l f → R l f
  add : ∀ z y, act (z+y) = act z + act y
  fits : ∀ z, Good n (act z)

theorem Solver.local_lift (s : Solver l n) (f : Raw S B) :
    ∃ t : Trial l n f, ∀ z, Good n z →
      t.act ((see f l).step z) = z + (see f l).step (s.act f z) := by
  let j := see f l
  obtain ⟨q,hq⟩ := j.partial_inverse n
  let a (z : R l f) := (q z).1 + j.step (s.act f (q z).1)
  have ha (z y) : a (z+y) = a z + a y := by
    simp only [a,map_add,Submodule.coe_add,s.add,step_add]
    abel
  refine ⟨⟨a,ha,fun z => ?_⟩,fun z hz => ?_⟩
  · have g : Good n (q z).1 := (q z).2
    exact g.add (s.low _ _)
  · let w := (q (j.step z)).1
    have g : Good n w := (q (j.step z)).2
    have e : j.step (w+z) = 0 := by rw [step_add,hq z hz,race_cancel]
    have h := s.solve _ _ (g.add hz) e
    rw [s.add,step_add] at h
    change w + (see f l).step (s.act f w) = z + (see f l).step (s.act f z)
    apply race_rev.mp
    rw [add_add_add_comm,h,race_cancel]

end Seq

end Barratt.Sym

end

/-! Transporting linear lifts between the labelled models. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U B E P : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {p : Cover E B} {f : Raw S B} {g : Raw T B} {r : Raw U B}

namespace Seq
open Link

variable {l : Seq p}

abbrev Makers (l : Seq p) (n : ℕ) :=
  ∀ i (x : B.el (Fin (i+1))), Trial l n (label 0 x)

def blend (t : Makers l n) (f : Raw S B) (z : R l f) : R l f :=
  (fun j => match j with
    | 0 => fun _ => 0
    | j+1 => fun x => ((t j (f.app x.1.1)).act
        (change l (Over.point f 0 x.1.1) z)).1 _ (vertex 0 x),
   fun a j => match j with
    | 0 => fun _ => 0
    | j+1 => fun x => ((t j (f.app x)).act (change l (Over.point f 0 x) z)).2 a _ id)

theorem blend_fits (t : Makers l n) (f : Raw S B) (z : R l f) :
    Good n (blend t f z) := by
  constructor
  · intro j h x
    cases j with
    | zero => rfl
    | succ j => exact ((t j _).fits _).fst _ h _
  · intro a j h x
    cases j with
    | zero => rfl
    | succ j => exact ((t j _).fits _).snd a _ h _

theorem blend_add (t : Makers l n) (f : Raw S B) (z y : R l f) :
    blend t f (z+y) = blend t f z + blend t f y := by
  apply Prod.ext
  · funext j x
    cases j with
    | zero => exact (zero_add (0 : F₂)).symm
    | succ j => simp only [blend,change_add,Trial.add,Prod.fst_add,Pi.add_apply]
  · funext a j x
    cases j with
    | zero => exact (zero_add (0 : F₂)).symm
    | succ j => simp only [blend,change_add,Trial.add,Prod.snd_add,Pi.add_apply]

theorem over_ext {a b : Over f g} (h : a.map = b.map) : a = b := by
  cases a; cases b; congr

theorem change_point (a : Raw S T) (z : R l g) (i : X) (x : S.el X) :
    change l (Over.point (a.then g) i x) (change l (⟨a,rfl⟩ : Over (a.then g) g) z) =
      change l (Over.point g i (a.app x)) z := by
  rw [change_then]
  apply congrArg (fun q => change l q z)
  exact over_ext (Raw.ext fun y => a.natural y x)

theorem blend_pre (t : Makers l n) (q : Over f g) (z : R l g) :
    blend t f (change l q z) = change l q (blend t g z) := by
  rcases q with ⟨a,rfl⟩
  apply Prod.ext
  · funext j x
    cases j with
    | zero => rfl
    | succ j => simp only [blend,change_point]; rfl
  · funext k j x
    cases j with
    | zero => rfl
    | succ j => simp only [blend,change_point]; rfl

theorem blend_step (s : Solver l n) (t : Makers l n)
    (e : ∀ i x z, Good n z → (t i x).act ((see (label 0 x) l).step z) =
      z + (see (label 0 x) l).step (s.act (label 0 x) z))
    {z : R l f} (h : Good n z) :
    blend t f ((see f l).step z) = z + (see f l).step (s.act f z) := by
  have g' := h.add (s.low f z)
  have he {j : ℕ} (x : S.el (Fin (j+1))) :
      (t j (f.app x)).act (change l (Over.point f 0 x) ((see f l).step z)) =
        change l (Over.point f 0 x) (z + (see f l).step (s.act f z)) := by
    rw [change_step,e _ _ _ (change_good h _),s.pre,change_add,change_step]
  apply Prod.ext
  · funext j x
    cases j with
    | zero => exact (g'.fst _ (Or.inl rfl) _).symm
    | succ j =>
      simp only [blend,he]
      change (z+(see f l).step (s.act f z)).1 _ (((Over.point f 0 x.1.1).up p).app (vertex 0 x)) = _
      rw [vertex_up]
  · funext a j x
    cases j with
    | zero => exact (g'.snd a _ (Or.inl rfl) _).symm
    | succ j =>
      simp only [blend,he]
      change (z+(see f l).step (s.act f z)).2 a _ ((label 0 x).app id) = _
      rw [label_id]

end Seq

end Barratt.Sym

end

/-! Local-to-global comparison, obtained without any convergence
or unbounded totalization assumption. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U B E P : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {p : Cover E B} {f : Raw S B} {g : Raw T B} {r : Raw U B}

namespace Seq
open Link

variable {l : Seq p}

theorem Solver.next (s : Solver l n) (h : Local l (n+1)) (h0 : Local l 0) :
    Nonempty (Solver l (n+1)) := by
  choose t ht using fun i (x : B.el (Fin (i+1))) => s.local_lift (label 0 x)
  refine ⟨⟨blend t,blend_add t,blend_fits t,fun f z => (see f l).good_step (blend_fits t f z),
    blend_pre t,?_⟩⟩
  intro S f z g e
  apply detect ((see f l).good_step (blend_fits t f z)) g
  intro i a x
  rw [change_step,← blend_pre]
  obtain ⟨w,hw,ew⟩ := (h i a _ _ (change_good g (Over.point f a x))
    (by rw [← change_step,e,change_zero])).2
  rw [← ew,blend_step s t ht hw,step_add]
  cases n with
  | zero =>
    have g' := s.low (label a (f.app x)) w
    have e' := (see (label a (f.app x)) l).square (s.fits _ w)
    have ez := (h0 i a _ _ g' e').1 rfl
    rw [ez,step_zero,add_zero]
  | succ n => rw [Link.square _ (s.fits _ w),add_zero]

theorem Solver.through (h : ∀ i, i ≤ n → Local l i) : Nonempty (Solver l n) := by
  induction n with
  | zero => exact Solver.zero (h 0 le_rfl)
  | succ n ih =>
    obtain ⟨s⟩ := ih (fun i hi => h i (by omega))
    exact s.next (h _ le_rfl) (h _ (Nat.zero_le _))

theorem global_bound (h : ∀ i, i ≤ n → Local l i) (f : Raw S B) :
    (see f l).Bound n := by
  obtain ⟨s⟩ := Solver.through h
  intro z g e
  refine ⟨?_,_,s.fits f z,s.solve f z g e⟩
  rintro rfl
  apply detect g (Good.zero _ _ _ _)
  intro i a x
  rw [change_zero]
  exact (h 0 le_rfl i a _ _ (change_good g _) (by rw [← change_step,e,change_zero])).1 rfl

end Seq

end Barratt.Sym

end
