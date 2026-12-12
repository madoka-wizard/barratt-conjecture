import Barratt.Sym.Unit

/-! Any labelled simplex of the cocycle object is a face
of one which also has the zero vertex as a face. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U B E P : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {p : Cover E B} {f : Raw S B} {g : Raw T B} {r : Raw U B}

def pad (u : Co X F₂) : Co (Option X) F₂ :=
  fun l => if l.all Option.isSome then u (l.filterMap id) else 0

theorem pad_some (u : Co X F₂) : pull some (pad u) = u := by
  funext l
  have e : (l.map some).all Option.isSome = true := by simp
  rw [pull_apply,pad,if_pos e]
  simp

theorem pad_none {u : Co X F₂} (h : u [] = 0) : pull (fun _ : Unit => none) (pad u) = 0 := by
  funext l; cases l <;> simp [pad,h]

theorem pad_len {u : Co X F₂} (h : Len n u) : Len n (pad u) := by
  intro l hl
  rw [pad]; split
  · have g (t : List (Option X)) (ht : t.all Option.isSome = true) :
        (t.filterMap id).length = t.length := by
      induction t with
      | nil => rfl
      | cons x t ih =>
        cases x with
        | none => simp at ht
        | some x =>
          simp only [List.all_cons,Option.isSome_some,Bool.true_and] at ht
          exact congrArg Nat.succ (ih ht)
    exact h _ (by rwa [g l (by assumption)])
  · rfl

def zeroMark (n : ℕ) := (Map.zero (delta ()) (K (n+1))).raw

theorem to_vertex (l : Seq (cobCover n))
    (h : (Seq.see (zeroMark n) l).Bound k) : Seq.Local l k := by
  intro i a x
  let w : Form (Option (Fin i)) n := ⟨pad (front a x.1),pad_len (x.2.1.front _)⟩
  let y := (cobCover n).map.app w
  let j := label none y
  let u : Raw (delta a) (delta (none : Option (Fin i))) :=
    ⟨fun z => some ∘ z,fun _ _ => rfl⟩
  have eu : (K (n+1)).res some y = x := by
    apply Subtype.ext
    change pull some (AS.d (pad (front a x.1))) = x.1
    rw [← d_pull,pad_some]
    have e := front_d x.1 a
    rw [x.2.2,show front a (0 : Co _ F₂) = 0 from rfl,eq_comm,sub_eq_zero] at e
    exact e.symm
  have gu : u.then j = label a x := by
    apply Raw.ext
    intro Z z
    change (K (n+1)).res (some ∘ z) y = (K (n+1)).res z x
    rw [← Obj.res_res,eu]
  have gv : (atPoint (none : Option (Fin i))).then j = zeroMark n := by
    apply Raw.ext
    intro Z z
    change (K (n+1)).res ((fun _ : Unit => none) ∘ z) y = (K (n+1)).pt
    have e : (K (n+1)).res (fun _ : Unit => none) y = (K (n+1)).pt := by
      apply Subtype.ext
      change pull (fun _ : Unit => none) (AS.d (pad (front a x.1))) = 0
      rw [← d_pull,pad_none (x.2.1.front a).nil,d_zero]
    rw [← Obj.res_res,e,Obj.res_pt]
  exact (Sec.test (⟨u,gu⟩ : Over (label a x) j) l).mpr
    ((Sec.test (⟨_,gv⟩ : Over (zeroMark n) j) l).mp h)

end Barratt.Sym

end

/-! A transgression consists of cocycles on two consecutive
classifying objects and a cochain on the space of primitives. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U B E P : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {p : Cover E B} {f : Raw S B} {g : Raw T B} {r : Raw U B}

def kernel (n : ℕ) : Map (K n) (forms n) where
  app x := ⟨x.1,x.2.1⟩
  base := rfl
  natural _ _ := rfl

theorem kernel_cob (n : ℕ) :
    (kernel n).then (cob n) = Map.zero (K n) (K (n+1)) :=
  Map.ext (fun x => Subtype.ext x.2.2)

structure Trans (n : ℕ) where
  low : Letter (K n)
  top : Letter (K (n+1))
  wt : top.wt = low.wt+1
  y : Op (forms n)
  dim : Degree low.wt y
  red : Reduced y
  eq : diff y = rest (cob n) top.op
  down : rest (kernel n) y = low.op

namespace Trans

def fundamental (n : ℕ) : Trans n where
  low := Letter.root n
  top := Letter.root (n+1)
  wt := rfl
  y := free n
  dim := free_dim n
  red := free_red n
  eq := free_diff n
  down := by
    apply op_ext
    intro X x; rw [eval_rest,eval_free,Letter.root,eval_fund]; rfl

def gen (c : Trans n) : Gen (cobCover n) where
  wt := c.low.wt
  datum := ⟨c.top.op,by rw [← c.wt]; exact c.top.cycle.dim,c.top.cycle.closed⟩
  witness := ⟨c.y,c.dim,c.eq⟩

abbrev Ground (n : ℕ) := (cobCover n).pullback (zeroMark n)
def blank (n : ℕ) : Sec (zeroMark n) :=
  ⟨0,Degree.zero _ _,by rw [diff_zero]; exact ((fund_cycle _).red.zero_map).symm⟩

def enter (n : ℕ) : Raw (K n) (Ground n) := (blank n).fixAt
theorem enter_iso (n : ℕ) : Iso (enter n) := (blank n).fix_iso

theorem restrict_enter (n : ℕ) :
    (enter n).then ((cobCover n).across (zeroMark n)) = (kernel n).raw := by
  apply Raw.ext
  intro X x
  apply Subtype.ext
  change x.1 + (0 : Co X F₂) = x.1
  rw [add_zero]

theorem off (c : Trans n) : (c.gen.datum.pre (zeroMark n)).x = 0 :=
  c.top.cycle.red.zero_map

theorem on (c : Trans n) : (enter n).pre (c.gen.trans (zeroMark n)).y = c.low.op := by
  change (enter n).pre (((cobCover n).across (zeroMark n)).pre c.y) = _
  rw [Raw.pre_pre,restrict_enter]
  exact c.down

abbrev rows (l : List (Trans n)) := l.map gen
abbrev under (l : List (Trans n)) := l.map low
abbrev M (l : List (Trans n)) := Seq.tower (zeroMark n) (rows l)
abbrev J (l : List (Trans n)) := Seq.see (zeroMark n) (rows l)
abbrev Vec (l : List (Trans n)) := Row (Seq.shp (rows l)) (delta ())
def readAt (l : List (Trans n)) (v : Vec l) := (enter n).pre ((J l).J v)

theorem readAt_base (u : Vec ([] : List (Trans n))) :
    readAt [] u = (toUnit (K n)).pre (u ()) := rfl

end Trans

end Barratt.Sym

end

/-! At the zero vertex the rows split. The comparison becomes
right multiplication by the restricted generator in cohomology. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S : Obj} {x y : Op S} {k d : ℕ}

theorem ClosedAt.flip (h : ClosedAt (k-d) x) (g : Cycle d y) :
    Vanish k (mult 0 y x + mult 0 x y) := by
  rcases h.1.cases with e|⟨j,hj,h'⟩
  · rw [e,mult_zero,zero_mult,zero_add]; exact Vanish.zero _ _
  refine ⟨mult 1 y x,?_,by
    rw [diff_mult_succ,h.2,g.closed,mult_zero,zero_mult,add_zero,add_zero]⟩
  by_cases e : k = 1
  · have r : d = 0 := by omega
    have q : j = 0 := by omega
    subst d; subst j
    have t : mult 1 y x = 0 := by
      apply op_ext
      intro X z
      rw [eval_mult,eval_zero]
      have h := g.dim z
      have g' := h' z
      exact higher_too_far h g' (by omega)
    rw [t]; exact Grade.zero _ _ _
  exact (g.dim.mult h' 1).grade (by omega)

@[simp] theorem ht_zero {L : Shape} (u : Row L S) : ht u 0 = 0 :=
  funext fun _ => mult_zero _ _

namespace Trans
variable {n m k i : ℕ} {a : Trans n} {l : List (Trans n)}

theorem splitD (a : Trans n) (l : List (Trans n)) (z : Vec (a::l)) :
    (M (a::l)).D z = join a.low.wt ((M l).D (lo z)) ((M l).D (hi z)) := by
  change ((M l).more (a.gen.datum.pre (zeroMark n))).D z = _
  rw [DG.more_D,DG.action,a.off,rt_zero,ht_zero,ht_zero,DG.zero]
  simp; rfl

theorem readAt_split (a : Trans n) (l : List (Trans n)) (z : Vec (a::l)) :
    readAt (a::l) z = readAt l (lo z) + mult 0 a.low.op (readAt l (hi z)) := by
  change (enter n).pre (((J l).more (a.gen.trans (zeroMark n))).J z) = _
  rw [Link.more_J,Link.extend,a.off,Raw.pre_zero,mult_zero,ht_zero,Link.zero,add_zero,
    add_zero,Raw.pre_add,Raw.pre_mult,on]
  rfl

theorem read_closed {v : Vec l} (h : (M l).Z k v) : ClosedAt k (readAt l v) :=
  ((J l).on_Z h).pre _

theorem split_Z {z : Vec (a::l)} (h : (M (a::l)).Z k z) :
    (M l).Z k (lo z) ∧ (M l).Z (k-a.low.wt) (hi z) := by
  have e := h.2
  rw [splitD] at e
  exact ⟨⟨h.1.lo,congrArg lo e⟩,⟨h.1.hi,congrArg hi e⟩⟩

theorem join_Z {u v : Vec l} (h : (M l).Z k u) (g : (M l).Z (k-a.low.wt) v) :
    (M (a::l)).Z k (join a.low.wt u v) :=
  ⟨h.1.join g.1,by
    rw [splitD]
    change join a.low.wt ((M l).D u) ((M l).D v) = 0
    rw [h.2,g.2,join_zero]⟩

theorem join_Bd {u v : Vec l} (h : (M l).Bd k u) (g : (M l).Bd (k-a.low.wt) v) :
    (M (a::l)).Bd k (join a.low.wt u v) := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨y,hy,rfl⟩ := g
  rw [show k-a.low.wt-1=k-1-a.low.wt by omega] at hy
  exact ⟨_,hx.join hy,by rw [splitD,lo_join,hi_join]⟩

end Trans

end Barratt.Sym

end

/-! Identify cycles at the vertex with tuples of scalars on
the square-free monomials, in both directions. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Trans
variable {n m k i : ℕ} {a : Trans n} {l : List (Trans n)}

open Letter

def Reads (l : List (Trans n)) (k : ℕ) (v : Vec l) (c : Coord (under l)) :=
  Vanish k (readAt l v + Letter.eval (under l) c)

theorem read_pair {u v : Vec l} {c b : Coord (under l)}
    (g : (M l).Z (k-a.low.wt) v) (e : Reads l k u c) (q : Reads l (k-a.low.wt) v b) :
    Reads (a::l) k (join a.low.wt u v) (pair a.low c b) := by
  have p := Vanish.prod (n := k) q a.low.cycle
  have r := (read_closed g).flip (k := k) a.low.cycle
  rw [mult_add] at p
  have t := r.add p
  rw [← add_assoc,add_assoc _ (mult 0 (readAt l v) _) (mult 0 (readAt l v) _),
    cancel,add_zero] at t
  unfold Reads at e ⊢
  rw [readAt_split]
  change Vanish k (readAt l u + mult 0 a.low.op (readAt l v) +
    Letter.eval (a.low :: under l) (pair a.low c b))
  rw [eval_pair,add_add_add_comm]
  exact e.add t

theorem read_all (l : List (Trans n)) {z : Vec l} (h : (M l).Z k z) :
    ∃ c, Mono (under l) k c ∧ Reads l k z c ∧ (c = 0 → (M l).Bd k z) := by
  induction l generalizing k with
  | nil =>
    have g : ClosedAt k (z ()) := ⟨h.1 (),congrFun h.2 ()⟩
    obtain ⟨c,hc,e⟩ := simplex_single () g
    have eq : scaled (delta ()) k c = constOp (delta ()) c := by
      unfold scaled
      split
      · rfl
      · rw [hc (by assumption),const_zero]
    rw [eq] at e
    refine ⟨fun _ => c,?_,?_,?_⟩
    · intro j hj; exact hc (Ne.symm hj)
    · exact e.pre (toUnit (K n))
    · intro he
      have g : c = 0 := congrFun he ()
      rw [g,const_zero,add_zero] at e
      obtain ⟨v,hv,ev⟩ := e
      exact ⟨fun _ => v,fun _ => hv,by funext j; cases j; exact ev⟩
  | cons a l ih =>
    obtain ⟨g,g'⟩ := split_Z h
    obtain ⟨c,hc,ec,fc⟩ := ih g
    obtain ⟨b,hb,eb,fb⟩ := ih g'
    have eq : join a.low.wt (lo z) (hi z) = z := join_ext rfl rfl
    refine ⟨pair a.low c b,hc.pair hb,?_,?_⟩
    · have r := read_pair (a := a) g' ec eb
      rw [eq] at r; exact r
    · intro e
      obtain ⟨t,t'⟩ := (pair_zero _ _ _).mp e
      have r := join_Bd (a := a) (fc t) (fb t')
      rw [eq] at r; exact r

theorem read_onto (l : List (Trans n)) {c : Coord (under l)} (h : Mono (under l) k c) :
    ∃ z, (M l).Z k z ∧ Reads l k z c := by
  induction l generalizing k with
  | nil =>
    have g := h.closed
    let x := Letter.eval (under ([] : List (Trans n))) c
    let y := (fromUnit (K n)).pre x
    have e : ClosedAt k y := g.pre _
    refine ⟨fun _ => y,⟨fun _ => e.1,funext fun _ => e.2⟩,?_⟩
    change Vanish k (constOp (K n) (c ()) + constOp (K n) (c ()))
    rw [cancel]; exact Vanish.zero _ _
  | cons a l ih =>
    change Mono (a.low::under l) k c at h
    obtain ⟨u,hu,eu⟩ := ih h.low
    obtain ⟨v,hv,ev⟩ := ih h.high
    have eq : pair a.low (Letter.low (a := a.low) (l := under l) c) (high (a := a.low) (l := under l) c) = c := coord_ext rfl rfl
    refine ⟨_,join_Z (a := a) hu hv,?_⟩
    have e := read_pair (a := a) hv eu ev
    rw [eq] at e; exact e

end Trans

end Barratt.Sym

end

/-! If the fiber has the indicated square-free basis, the total
comparison is injective in each degree through the given bound. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U B E P : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {p : Cover E B} {f : Raw S B} {g : Raw T B} {r : Raw U B}

namespace Trans
variable {l : List (Trans n)}

theorem vertex_lift (h : Letter.Spans (under l) k) : (J l).Lift k := by
  intro u hu
  obtain ⟨c,hc,ec⟩ := h (hu.pre (enter n))
  obtain ⟨v,hv,ev⟩ := read_onto l hc
  refine ⟨v,hv,(enter_iso n).detect (hu.add ((J l).on_Z hv)) ?_⟩
  have g := ec.add ev
  unfold readAt at g
  rw [add_add_add_comm,cancel,add_zero] at g
  exact g

theorem vertex_detect (h : Letter.Free (under l) k) : (J l).Detect k := by
  intro z hz e
  obtain ⟨c,hc,ec,r⟩ := read_all l hz
  exact r (h hc ((e.pre _).plus ec))

abbrev total (l : List (Trans n)) := Seq.tower (ident (K (n+1))).raw (rows l)
abbrev test (l : List (Trans n)) := Seq.see (ident (K (n+1))).raw (rows l)

theorem detects_total (h : ∀ i, i ≤ k → Letter.Basis (under l) i) :
    (test l).Detect k := by
  cases k with
  | zero =>
    intro z hz _
    rw [hz.1.vanish]; exact DG.Bd.zero _ _
  | succ k =>
    apply Link.Bound.detect
    apply Seq.global_bound
    intro i hi
    exact to_vertex _ (Link.comparison (vertex_lift (h i (by omega)).span)
      (vertex_detect (h (i+1) (by omega)).free))

end Trans

namespace Cover

def idLift (p : Cover E B) : Raw E (p.pullback (ident B).raw) where
  app x := ⟨(p.map.app x,x),rfl⟩
  natural _ _ := Subtype.ext (Prod.ext (p.map.natural _ _) rfl)

theorem idLift_eq (p : Cover E B) :
    (p.across (ident B).raw).then p.idLift = (ident _).raw :=
  Raw.ext (fun x => Subtype.ext (Prod.ext x.2.symm rfl))

theorem single (p : Cover E B) (h : Single E) : Single (p.pullback (ident B).raw) := by
  intro k u hu
  obtain ⟨c,hc,e⟩ := h (hu.pre p.idLift)
  have g := e.pre (p.across (ident B).raw)
  rw [Raw.pre_add,Raw.pre_pre,idLift_eq,Raw.pre_id,scaled_pre] at g
  exact ⟨c,hc,g⟩

end Cover

end Barratt.Sym

end

/-! The last complex has only the constants in the range of
the basis condition on the fiber. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Trans
variable {n m k i : ℕ} {a : Trans n} {l : List (Trans n)}

def base : (l : List (Trans n)) → UnitMap (total l)
  | [] => plainUnit _
  | a::l => (base l).more (a.gen.datum.pre (ident _).raw)

theorem base_J (l : List (Trans n)) (x : Op (K (n+1))) :
    (test l).J ((base l).img x) =
      ((cobCover n).down (ident _).raw).pre x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change ((test l).more (a.gen.trans (ident _).raw)).J
      (join a.gen.wt ((base l).img x) 0) = _
    rw [Link.more_low,ih]

theorem total_unit (h : ∀ i, i ≤ k → Letter.Basis (under l) i) : (base l).Basis [] k := by
  have t : Single ((cobCover n).pullback (ident _).raw) := (cobCover n).single (forms_single n)
  constructor
  · intro z hz
    obtain ⟨c,hc,e⟩ := t ((test l).on_Z hz)
    have g : Letter.Mono ([] : List (Letter (K (n+1)))) k (fun _ => c) :=
      fun _ he => hc (Ne.symm he)
    refine ⟨_,g,detects_total h (hz.add ((base l).top_closed g)) ?_⟩
    rw [Link.add,UnitMap.top,base_J]
    change Vanish k ((test l).J z + constOp _ c)
    have eq : scaled _ k c = constOp ((cobCover n).pullback (ident _).raw) c := by
      unfold scaled
      split
      · rfl
      · rw [hc (by assumption),const_zero]
    rwa [eq] at e
  · intro c hc e
    have g := (test l).on_Bd e
    rw [UnitMap.top,base_J] at g
    funext j
    cases j
    by_cases q : k = 1
    · subst k
      exact vanish_const ((cobCover n).pullback (ident _).raw) g
    exact hc.single q

end Trans

end Barratt.Sym

end
