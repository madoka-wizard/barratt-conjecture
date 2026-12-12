import Barratt.Sym.TotalUnit
import Barratt.Sym.Binary
import Barratt.Sym.Basis

/-! The cochain transgression formula for a Steenrod square.
The correction term uses the primitive and its differential. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U B E P : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {p : Cover E B} {f : Raw S B} {g : Raw T B} {r : Raw U B}

variable {u : Op S}

theorem square_eq {i : ℕ} (h : i ≤ n) (u : Op S) : square n i u = mult (n-i) u u := by
  apply op_ext
  intro X x; rw [eval_square,AS.sq,if_pos h,eval_mult]

theorem diff_diagonal (h : Degree n u) (k : ℕ) :
    diff (mult k u u) = mult k (diff u) u + mult k u (diff u) := by
  apply op_ext
  intro X x
  rw [eval_diff,eval_mult,d_square _ _ (h.nil x),eval_add,eval_mult,eval_mult,eval_diff]

def corr (n k : ℕ) (u : Op S) :=
  square n k u + mult (n-k+1) u (diff u)

theorem corr_dim (h : Degree n u) (e : k ≤ n) : Degree (n+k) (corr n k u) := by
  refine (h.square k).add ?_
  rw [show n+k=n+(n+1)-(n-k+1) by omega]
  exact h.mult h.diff _

theorem corr_diff (h : Degree n u) (e : k ≤ n) :
    diff (corr n k u) = square (n+1) k (diff u) := by
  rw [corr,square_eq e,square_eq (by omega : k ≤ n+1),show n+1-k=n-k+1 by omega,
    diff_add,diff_diagonal h,diff_mult_succ,diff_diff,mult_zero,add_zero]
  funext i x; simp only [Pi.add_apply]; grind

theorem corr_restrict (f : Map T S) (h : rest f (diff u) = 0) (n k : ℕ) :
    rest f (corr n k u) = square n k (rest f u) := by
  rw [corr,rest_add,rest_square,rest_mult,h,mult_zero,add_zero]

theorem Letter.twice_eq (a : Letter S) : a.twice = a.sq a.wt := by
  unfold twice sq
  congr 1
  rw [square_eq le_rfl,Nat.sub_self]

namespace Trans

def sq (a : Trans n) (k : ℕ) (h : k ≤ a.low.wt) : Trans n where
  low := a.low.sq k
  top := a.top.sq k
  wt := by change a.top.wt+k = a.low.wt+k+1; rw [a.wt]; omega
  y := corr a.low.wt k a.y
  dim := corr_dim a.dim h
  red := (a.red.square _ _).add (a.red.mult _ _)
  eq := by
    change diff _ = rest _ (square a.top.wt k a.top.op)
    rw [corr_diff a.dim h,a.eq,rest_square,a.wt]
  down := by
    have e : rest (kernel n) (diff a.y) = 0 := by
      rw [a.eq,rest_rest,kernel_cob,a.top.cycle.red.zero_map]
    rw [corr_restrict _ e,a.down]; rfl

end Trans

inductive Word (n : ℕ) : Letter (K n) → Prop
  | start : Word n (Letter.root n)
  | step {a : Letter (K n)} (h : Word n a) (i : ℕ) (e : i ≤ a.wt) : Word n (a.sq i)

theorem Word.lift {a : Letter (K n)} (h : Word n a) :
    ∃ b : Trans n, b.low = a ∧ Word (n+1) b.top := by
  induction h with
  | start => exact ⟨Trans.fundamental n,rfl,.start⟩
  | step g i e ih =>
    obtain ⟨b,rfl,hb⟩ := ih
    exact ⟨b.sq i e,rfl,hb.step _ (by rw [b.wt]; omega)⟩

end Barratt.Sym

end

/-! The two values of a zero-cocycle account for all nonempty
simplices of the zeroth classifying object. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U B E P : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {p : Cover E B} {f : Raw S B} {g : Raw T B} {r : Raw U B}

variable {u v : Op S}

theorem right_unit (h : Grade n 0 u) : mult 0 u (constOp S 1) = u := by
  apply op_ext
  intro X x
  rw [eval_mult,higher_zero,eval_constOp]
  funext l
  rcases l with _|⟨a,l⟩
  · rw [cup_nil,h.nil]
  · rw [cup_vertex_constant,mul_one]

theorem const_add (S : Obj) (a b : F₂) :
    constOp S (a+b) = constOp S a + constOp S b := by
  funext i x; simp only [constOp,Pi.add_apply]; split <;> simp

namespace Zero

def pt (c : F₂) : Raw (delta ()) (K 0) := encode (const_deg _ c) (const_diff _ _)
theorem pt_fund (c : F₂) : (pt c).pre (fund 0) = constOp (delta ()) c :=
  encode_fund _ _

theorem point (x : (K 0).el X) (a : X) :
    x = (pt (x.1 [a])).app ((delta ()).pt (X := X)) := by
  apply Subtype.ext
  change x.1 = eval (constOp (delta ()) (x.1 [a])) (delta ()).pt
  rw [eval_constOp]
  funext l
  by_cases h : l.length = 1
  · obtain ⟨b,rfl⟩ : ∃ b, l = [b] := by
      cases l with
      | nil => simp at h
      | cons b l => simp at h; exact ⟨b,by rw [h]⟩
    have e := congrFun x.2.2 [a,b]
    change x.1 [b] - (x.1 [a] - 0) = 0 at e
    rw [sub_zero,sub_eq_zero] at e
    exact e
  · exact (x.2.1 _ h).trans ((vertex_len _ _ h).symm)

theorem ext {u v : Op (K 0)} (h : Grade n 0 u) (g : Grade n 0 v)
    (e : (pt 0).pre u = (pt 0).pre v) (q : (pt 1).pre u = (pt 1).pre v) : u = v := by
  funext i x
  cases i with
  | zero => rw [h 0 (Or.inl rfl),g 0 (Or.inl rfl)]
  | succ i =>
    have t : ∀ c, (pt c).pre u = (pt c).pre v := by
      intro c; rcases binary c with rfl|rfl <;> assumption
    rw [point x 0]
    exact congrFun (congrFun (t _) _) (delta ()).pt

theorem split {x : Op (K 0)} (h : ClosedAt n x) :
    let a := (toUnit (K 0)).pre ((pt 0).pre x)
    let b := (toUnit (K 0)).pre ((pt 1).pre x)
    x = a + mult 0 (a+b) (fund 0) := by
  intro a b
  have g : Grade n 0 (a+b) := ((h.1.pre (pt 0)).pre _).add ((h.1.pre (pt 1)).pre _)
  have f (i : F₂) (z : Op (delta ())) : (pt i).pre ((toUnit (K 0)).pre z) = z := rfl
  have ha : Grade n 0 a := (h.1.pre (pt 0)).pre _
  apply ext h.1 (ha.add (g.rt (fund_cycle 0).dim))
  · unfold a b
    rw [Raw.pre_add,Raw.pre_mult,pt_fund,const_zero,mult_zero,add_zero,f]
  · rw [Raw.pre_add,Raw.pre_mult,pt_fund,right_unit (g.pre _),Raw.pre_add]
    unfold a b
    rw [f,f,← add_assoc,cancel,zero_add]

end Zero

end Barratt.Sym

end

/-! The fundamental class together with the constant class is
the initial basis for the induction on the classifying objects. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U B E P : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {p : Cover E B} {f : Raw S B} {g : Raw T B} {r : Raw U B}

namespace Zero

theorem single {u : Op (K 0)} (h : ClosedAt n u) (c : F₂) :
    ∃ a : F₂, (n ≠ 1 → a = 0) ∧ Vanish n
      ((toUnit (K 0)).pre ((pt c).pre u) + constOp (K 0) a) := by
  obtain ⟨a,ha,e⟩ := simplex_single () (h.pre (pt c))
  have g := e.pre (toUnit (K 0))
  rw [Raw.pre_add,scaled_pre,scaled] at g
  split at g
  · exact ⟨_,ha,g⟩
  · exact ⟨0,fun _ => rfl,by rw [const_zero]; exact g⟩

open Letter

theorem base : Letter.Basis [Letter.root 0] n := by
  constructor
  · intro u hu
    obtain ⟨a,ha,ea⟩ := single hu 0
    obtain ⟨b,hb,eb⟩ := single hu 1
    have qa : Mono ([] : List (Letter (K 0))) n (fun _ => a) := fun _ h => ha (Ne.symm h)
    have qb : Mono ([] : List (Letter (K 0))) n (fun _ => b) := fun _ h => hb (Ne.symm h)
    let r := Letter.root 0
    refine ⟨pair r (l := []) (fun _ => a) (fun _ => a+b),qa.pair (qa.add qb),?_⟩
    rw [eval_pair]
    change Vanish n (u + (constOp _ a + mult 0 (constOp _ (a+b)) (fund 0)))
    have e := ea.add eb
    rw [add_add_add_comm] at e
    have g := ea.add (Vanish.prod (n := n) (d := 0) e (fund_cycle 0))
    rw [mult_add,add_add_add_comm] at g
    rw [split hu,const_add]
    exact g
  · intro c hc e
    let a := (Letter.low c) ()
    let b := (Letter.high c) ()
    by_cases q : n = 1
    · subst n
      have g := e.first
      rw [eval_cons] at g
      change constOp (K 0) a + mult 0 (constOp (K 0) b) (fund 0) = 0 at g
      have h := congrArg (pt 0).pre g
      rw [Raw.pre_add,Raw.pre_mult,pt_fund,const_zero,mult_zero,add_zero,pre_const,Raw.pre_zero] at h
      have ha : a = 0 := congrFun (congrFun h 1) (delta ()).pt
      have f := congrArg (pt 1).pre g
      rw [Raw.pre_add,Raw.pre_mult,pt_fund,pre_const,pre_const,ha,const_zero,zero_add,
        right_unit ((const_deg _ _).grade rfl),Raw.pre_zero] at f
      have hb : b = 0 := congrFun (congrFun f 1) (delta ()).pt
      exact coord_ext (funext fun i => by cases i; exact ha)
        (funext fun i => by cases i; exact hb)
    · exact coord_ext (funext fun i => by cases i; exact hc.low.single q)
        (funext fun i => by cases i; exact hc.high.single q)

end Zero

end Barratt.Sym

end

/-! Undo a finite tower one generator at a time. This gives
the basis in the base directly from the basis in the fiber. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Trans
variable {n m k i : ℕ} {a : Trans n} {l : List (Trans n)}

def extend (k : ℕ) : List (Trans n) → List (Letter (K (n+1))) → List (Letter (K (n+1)))
  | [], b => b
  | c::r, b => extend k r (c.top.powers k b)

theorem one_step {b : List (Letter (K (n+1)))} (h : (base (a::l)).Through b k) :
    (base l).Through (a.top.powers k b) k := by
  let A := a.gen.datum.pre (ident _).raw
  have g : (base l).Each b a.top k := by
    intro i hi
    exact UnitMap.regular_of_more (A := A) a.wt rfl (h i hi) (h (i-1) (by omega))
  exact g.powers (by rw [a.wt]; omega) k (by omega)

theorem undo (l : List (Trans n)) {b : List (Letter (K (n+1)))} (h : (base l).Through b k) :
    ∀ i, i ≤ k → Letter.Basis (extend k l b) i := by
  induction l generalizing b with
  | nil => exact fun i hi => UnitMap.plain_basis (h i hi)
  | cons a r ih => exact ih (one_step h)

theorem propagate (l : List (Trans n)) (k : ℕ)
    (h : ∀ i, i ≤ k → Letter.Basis (under l) i) :
    ∀ i, i ≤ k → Letter.Basis (extend k l []) i :=
  undo l (fun i hi => total_unit (fun j hj => h j (by omega)))

end Trans

end Barratt.Sym

end

/-! In every finite range, all cohomology of the cocycle
object has a square-free basis on iterated Steenrod squares.
This includes the cup-square powers among the generators. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U B E P : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {p : Cover E B} {f : Raw S B} {g : Raw T B} {r : Raw U B}

def Words (l : List (Letter (K n))) := ∀ a ∈ l, Word n a

theorem Words.lift {l : List (Letter (K n))} (h : Words l) :
    ∃ r : List (Trans n), Trans.under r = l ∧ Words (r.map Trans.top) := by
  induction l with
  | nil => exact ⟨[],rfl,by intro a e; cases e⟩
  | cons a l ih =>
    obtain ⟨b,hb,gb⟩ := (h a (List.mem_cons_self ..)).lift
    obtain ⟨r,rfl,hr⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    refine ⟨b::r,by simp [Trans.under,hb],?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with e|e
    · exact e.symm ▸ gb
    · exact hr _ e

theorem Words.powers {l : List (Letter (K n))} {a : Letter (K n)}
    (h : Words l) (g : Word n a) (k : ℕ) : Words (a.powers k l) := by
  induction k generalizing a l with
  | zero => exact h
  | succ k ih =>
    apply ih
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|e
      · exact g
      · exact h _ e
    · rw [Letter.twice_eq]; exact g.step _ le_rfl

theorem Words.extend {l : List (Letter (K (n+1)))} {r : List (Trans n)}
    (h : Words l) (g : Words (r.map Trans.top)) (k : ℕ) : Words (Trans.extend k r l) := by
  induction r generalizing l with
  | nil => exact h
  | cons a r ih =>
    exact ih (h.powers (g a.top (List.mem_cons_self ..)) k)
      (fun z hz => g z (List.mem_cons_of_mem _ hz))

theorem em_basis (n k : ℕ) :
    ∃ l : List (Letter (K n)), Words l ∧ ∀ i, i ≤ k → Letter.Basis l i := by
  induction n with
  | zero =>
    exact ⟨[Letter.root 0],by intro x hx; rw [List.mem_singleton.mp hx]; exact Word.start,
      fun _ _ => Zero.base⟩
  | succ n ih =>
    obtain ⟨l,h,g⟩ := ih
    obtain ⟨r,rfl,t⟩ := h.lift
    exact ⟨Trans.extend k r [],Words.extend (by intro a e; cases e) t k,Trans.propagate r k g⟩

end Barratt.Sym

end

/-! In the linear range, a reduced primary operation is a
linear combination of iterated squares of the universal class. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U B E P : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {p : Cover E B} {f : Raw S B} {g : Raw T B} {r : Raw U B}

namespace Letter
open Sym

theorem no_terms {l : List (Letter S)} {c : Coord l} (h : Mono l k c)
    (g : ∀ a ∈ l, k ≤ a.wt) :
    ∃ b : F₂, (k ≠ 1 → b = 0) ∧ Letter.eval l c = constOp S b := by
  induction l with
  | nil => exact ⟨_,h.single,rfl⟩
  | cons a l ih =>
    obtain ⟨b,hb,e⟩ := ih h.low (fun i hi => g i (List.mem_cons_of_mem _ hi))
    have z := h.high
    rw [Nat.sub_eq_zero_of_le (g a (List.mem_cons_self ..))] at z
    exact ⟨b,hb,by rw [eval_cons,z.vanish,eval_zero,zero_mult,e,add_zero]⟩

theorem from_single {l : List (Letter S)} {c : Coord l} (h : Mono l k c)
    (g : ∀ a ∈ l, k ≤ a.wt) (e : k ≠ 1) : Letter.eval l c = 0 := by
  obtain ⟨b,hb,q⟩ := no_terms h g
  rw [q,hb e,const_zero]

end Letter

theorem Word.lower {a : Letter (K n)} (h : Word n a) : n ≤ a.wt := by
  induction h with
  | start => exact le_rfl
  | step h i e ih => simp only [Letter.sq]; omega

theorem Vanish.cls_zero {x : Op S} (e : Vanish k x) : cls x = 0 := by
  obtain ⟨u,_,rfl⟩ := e
  exact cls_diff _

theorem em_starts (n : ℕ) : Starts (K n) n := by
  intro i x hi h
  obtain ⟨l,w,g⟩ := em_basis n (i+1)
  obtain ⟨c,hc,e⟩ := (g _ le_rfl).span (u := x) ⟨h.dim.grade rfl,h.closed⟩
  obtain ⟨b,hb,eb⟩ := Letter.no_terms hc (fun a ha => Nat.le_trans hi (w a ha).lower)
  rw [eb] at e
  by_cases q : i = 0
  · subst i
    have r := congrFun (congrFun e.first 1) (K n).pt
    have z : x 1 (K n).pt = 0 := by
      have t := congrFun (h.red (X := Unit)) [()]
      rw [eval,Obj.res_pt] at t
      exact t
    change x 1 (K n).pt + b = 0 at r
    rw [z,zero_add] at r
    rw [r,const_zero,add_zero] at e; exact e.cls_zero
  · rw [hb (by omega),const_zero,add_zero] at e; exact e.cls_zero

theorem low_word {P : Classes (K n) → Prop} (z : P 0)
    (add : ∀ u v, P u → P v → P (u+v))
    (word : ∀ a : Letter (K n), Word n a → a.wt = k → P (cls a.op))
    {l : List (Letter (K n))} (g : Words l) (hk : k < n+n) (hp : 0 < k)
    {c : Letter.Coord l} (h : Letter.Mono l (k+1) c) : P (cls (Letter.eval l c)) := by
  induction l with
  | nil =>
    rw [Letter.from_single h (by intro a e; cases e) (by omega),map_zero]; exact z
  | cons a l ih =>
    have w := g a (List.mem_cons_self ..)
    have f : Words l := fun i hi => g i (List.mem_cons_of_mem _ hi)
    have e := w.lower
    obtain ⟨b,hb,eb⟩ := Letter.no_terms h.high (fun x hx => by
      have := (f x hx).lower
      omega)
    rw [Letter.eval_cons,map_add,eb]
    apply add _ _ (ih f h.low)
    rcases binary b with rfl|rfl
    · rw [const_zero,zero_mult,map_zero]; exact z
    · have he : a.wt = k := by
        have q : k+1-a.wt = 1 := by by_contra t; exact one_ne_zero (hb t)
        omega
      have eq : mult 0 (constOp (K n) 1) a.op = a.op := by
        apply op_ext
        intro X x
        rw [eval_mult,higher_zero,eval_constOp]
        funext t
        cases t with
        | nil => rw [cup_nil,a.cycle.dim.nil]
        | cons => rw [vertex_cup,one_mul]
      rw [eq]; exact word a w he

theorem primary_induction {P : Classes (K n) → Prop} (z : P 0)
    (add : ∀ u v, P u → P v → P (u+v))
    (word : ∀ a : Letter (K n), Word n a → a.wt = k → P (cls a.op))
    (hk : k < n+n) {u : Op (K n)} (h : Cycle k u) : P (cls u) := by
  by_cases p : k < n
  · rw [em_starts n p h]; exact z
  obtain ⟨l,w,g⟩ := em_basis n (k+1)
  obtain ⟨c,hc,e⟩ := (g _ le_rfl).span (u := u) ⟨h.dim.grade rfl,h.closed⟩
  have t := e.cls_zero
  rw [map_add,rev_add] at t
  rw [t]
  exact low_word z add word w hk (by omega) hc

end Barratt.Sym

end
