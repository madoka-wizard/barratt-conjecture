import Barratt.Sym.UnitIndex
import Barratt.Sym.Grid.Value
import Barratt.AS.Adem.Edge

/-! Locating one specified admissible word in the finite
basis. Only its first occurrence is used. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Index
variable {n m k i j d : ℕ} {u v w : List ℕ}

open Letter
variable {l : ListOf}

abbrev coords (n : ℕ) (l : ListOf) := Coord (l.map (letter n))
def mark (n : ℕ) : (l : ListOf) → List ℕ → coords n l
  | [],_ => 0
  | x::l,u => if u = x then pair (letter n x) (l := l.map (letter n)) 0 (one _)
    else pair (letter n x) (mark n l u) 0

theorem mark_mono (n : ℕ) (l : ListOf) (u : List ℕ) :
    Mono (l.map (letter n)) (n+u.sum+1) (mark n l u) := by
  induction l with
  | nil => exact Mono.zero _ _
  | cons x l ih =>
    rw [mark]; split
    · subst x
      exact (Mono.zero _ _).pair (by rw [weight,Nat.add_sub_cancel_left]; exact mono_one _)
    · exact ih.pair (Mono.zero _ _)

theorem mark_eval (n : ℕ) (h : u ∈ l) :
    Letter.eval (l.map (letter n)) (mark n l u) = (letter n u).op := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    rw [mark]; split
    · subst x
      change Letter.eval (letter n u :: l.map (letter n)) (pair _ 0 (one _)) = _
      rw [eval_pair,eval_one,Letter.eval_zero,zero_add]
      apply op_ext
      intro X y
      rw [eval_mult,higher_zero,eval_constOp]
      funext t
      cases t with
      | nil => rw [cup_nil,(letter _ _).cycle.dim.nil]
      | cons => rw [vertex_cup,one_mul]
    · rename_i e
      change Letter.eval (letter n x :: l.map (letter n)) (pair _ (mark n l u) 0) = _
      rw [eval_pair,Letter.eval_zero,zero_mult,add_zero,ih ((List.mem_cons.mp h).resolve_left e)]

theorem coord_detect (n : ℕ) (h : u ∈ l) :
    ∃ i, ∀ v, mark n l v i = if v = u then 1 else 0 := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    by_cases q : u = x
    · subst x
      refine ⟨.inr (empty (l.map (letter n))),fun v => ?_⟩
      rw [mark]; split
      · exact one_empty _
      · rfl
    obtain ⟨i,hi⟩ := ih ((List.mem_cons.mp h).resolve_left q)
    refine ⟨.inl i,fun v => ?_⟩
    rw [mark]; split
    · rename_i e; subst v
      rw [if_neg (Ne.symm q)]; rfl
    · exact hi v

end Index

end Barratt.Sym

end

/-! No nonzero linear combination of distinct admissible
operations of the given degree is a boundary. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Index
variable {n m k i j d : ℕ} {u v w : List ℕ}

open Letter
def atom (n : ℕ) (u : List ℕ) := cls (letter n u).op

theorem independent (s : Finset (List ℕ)) (n k : ℕ) (p : 0 < k)
    (h : ∀ u ∈ s, Valid n u ∧ n+u.sum = k) (c : List ℕ → F₂)
    (e : ∑ u ∈ s, c u • atom n u = 0) : ∀ u ∈ s, c u = 0 := by
  let l := book n (k+1)
  have g : ∀ u ∈ s, u ∈ l := fun u hu => book_mem (h _ hu).1 (by have := (h _ hu).2; omega)
  let a := ∑ u ∈ s, c u • mark n l u
  have ha : Mono (l.map (letter n)) (k+1) a := by
    apply Mono.sum
    intro u hu
    rw [← (h u hu).2]
    exact (mark_mono _ _ _).smul _
  have ea : cls (Letter.eval _ a) = 0 := by
    change cls (Letter.linear (l.map (letter n)) a) = 0
    simp only [a,map_sum,map_smul]
    refine Eq.trans (Finset.sum_congr rfl ?_) e
    intro u hu
    change c u • cls (Letter.eval _ (mark n l u)) = c u • cls (letter n u).op
    rw [mark_eval _ (g _ hu)]
  have q := free_cls (book_basis n (k+1) _ le_rfl).free p ha ea
  intro u hu
  obtain ⟨i,hi⟩ := coord_detect n (g _ hu)
  have b := congrFun q i
  simp only [a,Finset.sum_apply,Pi.smul_apply,hi,smul_eq_mul,mul_ite,mul_zero,mul_one,
    Finset.sum_ite_eq',if_pos hu,Pi.zero_apply] at b
  exact b

theorem atom_nonzero (p : 0 < n) (h : Valid n u) : atom n u ≠ 0 := by
  intro e
  have eq := independent {u} n (n+u.sum) (by omega) (by
    intro v hv; rw [Finset.mem_singleton.mp hv]; exact ⟨h,rfl⟩) (fun _ => 1) (by simp [e])
    u (Finset.mem_singleton_self _)
  exact one_ne_zero eq

theorem fund_nonzero (p : 0 < n) : cls (fund n) ≠ 0 := atom_nonzero p (.nil _)

end Index

end Barratt.Sym

end

/-! A spanning induction using only admissible indices of
the prescribed weight in the linear range. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Index
variable {n m k i j d : ℕ} {u v w : List ℕ}

open Letter
theorem induct_atoms {P : Classes (K n) → Prop} (z : P 0)
    (add : ∀ u v, P u → P v → P (u+v))
    (base : ∀ a, Valid n a → n+a.sum = k → P (atom n a))
    (hk : k < n+n) {v : Op (K n)} (h : Cycle k v) : P (cls v) := by
  by_cases p : k < n
  · rw [em_starts n p h]; exact z
  obtain ⟨c,hc,e⟩ := (book_basis n (k+1) _ le_rfl).span (u := v) ⟨h.dim.grade rfl,h.closed⟩
  have t := e.cls_zero
  rw [map_add,rev_add] at t
  rw [t]
  have frame : ∀ l : ListOf, Admitted n l →
      ∀ c, Mono (l.map (letter n)) (k+1) c → P (cls (Letter.eval _ c)) := by
    intro l
    induction l with
    | nil =>
      intro _ c g
      rw [from_single g (by intro a e; cases e) (by omega),map_zero]; exact z
    | cons x l ih =>
      intro g c r
      change Mono (letter n x :: l.map (letter n)) (k+1) c at r
      change P (cls (Letter.eval (letter n x :: l.map (letter n)) c))
      obtain ⟨b,hb,eb⟩ := no_terms r.high (fun i hi => by
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
        simp only [weight]; omega)
      rw [eval_cons,map_add,eb]
      apply add _ _ (ih (fun u hu => g u (List.mem_cons_of_mem _ hu)) _ r.low)
      rcases binary b with rfl|rfl
      · rw [const_zero,zero_mult,map_zero]; exact z
      · have q : k+1-(letter n x).wt = 1 := by by_contra t; exact one_ne_zero (hb t)
        rw [weight] at q
        have h₀ : mult 0 (constOp (K n) 1) (letter n x).op = (letter n x).op := by
          apply op_ext
          intro X y
          rw [eval_mult,higher_zero,eval_constOp]
          funext j
          cases j with
          | nil => rw [cup_nil,(letter _ _).cycle.dim.nil]
          | cons => rw [vertex_cup,one_mul]
        rw [h₀]; exact base _ (g _ (List.mem_cons_self ..)) (by omega)
  exact frame _ (book_valid _ _) c hc

end Index

end Barratt.Sym

end

/-! Symmetric binomial relations among universal operations. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U B E P : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {p : Cover E B} {f : Raw S B} {g : Raw T B} {r : Raw U B}

namespace Adem
open AS.Quad (factor coeff coeff_small)
variable {u : Op S}

theorem unstable {n s : ℕ} (h : n < s) : square n s u = 0 := by
  apply op_ext
  intro X x; rw [eval_square,sq_unstable h,eval_zero]

@[simp] theorem square_zero (n k : ℕ) : square n k (0 : Op S) = 0 := by
  apply op_ext; intro X x
  rw [eval_square,eval_zero,AS.sq]
  split
  · rw [zero_higher]
  · rfl

def composed (n t s : ℕ) (u : Op S) := square (n+s) (t-s) (square n s u)
def partTerm (n t p s : ℕ) (u : Op S) :=
  cls (factor n p s • composed n t s u)

theorem part_support {n t p s : ℕ} (h : partTerm n t p s u ≠ 0) :
    s ≤ n ∧ n-s ≤ p ∧ p ≤ 2*(n-s) ∧ t-s ≤ n+s := by
  unfold partTerm composed at h
  have he : factor n p s ≠ 0 := by
    intro he; rw [he,zero_smul,map_zero] at h; contradiction
  unfold factor at he
  split at he
  case isFalse => contradiction
  case isTrue h₀ =>
    refine ⟨?_,h₀,?_,?_⟩
    · by_contra! e
      rw [unstable e] at h
      rw [square_zero,smul_zero,map_zero] at h; contradiction
    · by_contra! e
      exact he (coeff_small (by omega))
    · by_contra! e
      rw [unstable e,smul_zero,map_zero] at h; contradiction

def relation (n t p : ℕ) (u : Op S) :=
  ∑ s ∈ Finset.range (t+1), partTerm n t p s u

theorem reindex {n t p q : ℕ} (h : Degree n u) (e : p + q + t = 3*n) :
    (∑ j ∈ Finset.range (q+1), mid q p j u) = relation n t p u := by
  rw [← Finset.sum_filter_of_ne (p := fun j => (p+j)%2 = 0 ∧ j ≤ (p+j)/2 ∧
    (p+j)/2 ≤ n ∧ q-j ≤ n+n-(p+j)/2) (fun _ _ hz => mid_support h hz)]
  symm
  rw [relation,← Finset.sum_filter_of_ne (p := fun s => s ≤ n ∧ n-s ≤ p ∧
    p ≤ 2*(n-s) ∧ t-s ≤ n+s) (fun _ _ hz => part_support hz)]
  apply Finset.sum_nbij' (fun s => 2*(n-s)-p) (fun j => n - (p+j)/2)
  · simp only [Finset.mem_filter,Finset.mem_range]; intros; omega
  · simp only [Finset.mem_filter,Finset.mem_range]; intros; omega
  · simp only [Finset.mem_filter,Finset.mem_range]; intros; omega
  · simp only [Finset.mem_filter,Finset.mem_range]; intros; omega
  · intro s hs
    simp only [Finset.mem_filter,Finset.mem_range] at hs
    have hc : coeff (n-s) (p-(n-s)) = coeff (n-s) (2*(n-s)-p) := by
      unfold AS.Quad.coeff; rw [Nat.choose_symm_of_eq_add (show n-s = p-(n-s) + (2*(n-s)-p) by omega)]
    rw [partTerm,factor,if_pos hs.2.2.1,hc,composed,square_eq hs.2.2.2.2,square_eq hs.2.1,mid,if_pos (by omega),show (p+(2*(n-s)-p))/2 = n-s by omega,
      show q-(2*(n-s)-p) = n+s-(t-s) by omega]

theorem symmetric_relation {n t p q : ℕ} (hc : Cycle n u)
    (e : p+q+t = 3*n) : relation n t p u = relation n t q u := by
  rw [← reindex hc.dim e,← reindex hc.dim (show q+p+t = 3*n by omega),
    ← grid_value hc,← grid_value hc]
  exact interchange hc q p


end Adem

end Barratt.Sym

end

/-! A concrete suspension of universal labels. Restricting
the trace to this family desuspends primary identities. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U B E P : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {p : Cover E B} {f : Raw S B} {g : Raw T B} {r : Raw U B}

variable {u : Op S}

def traceLinear (S : Obj) : Op S →ₗ[F₂] Classes (loop S) where
  toFun v := cls (trace (splitBase v))
  map_add' v w := by
    have e : splitBase (v+w) = splitBase v + splitBase w := by
      simp only [splitBase,rest_add]; abel
    rw [e,trace_add,map_add]
  map_smul' t v := by
    change cls _ = t • _
    rcases binary t with rfl|rfl <;> simp [splitBase]

def sigma (S : Obj) : Classes S →ₗ[F₂] Classes (loop S) :=
  (LinearMap.range (differential S)).liftQ (traceLinear S) (by
    rintro _ ⟨x,rfl⟩
    change cls (trace (splitBase (diff x))) = 0
    rw [← diff_split,(split_red x).trace_diff,cls_diff])

theorem sigma_cls (h : Reduced u) : sigma S (cls u) = cls (trace u) := by
  change cls (trace (splitBase u)) = cls (trace u)
  rw [h.splitBase]

theorem pad_nat (f : X → Y) (v : Co Y F₂) :
    pad (pull f v) = pull (Option.map f) (pad v) := by
  have g (l : List (Option X)) :
      (l.map (Option.map f)).filterMap id = (l.filterMap id).map f := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      cases x with
      | none => exact ih
      | some x => exact congrArg (List.cons (f x)) ih
  have e : (Option.isSome ∘ Option.map f) = Option.isSome := by
    funext x; cases x <;> rfl
  funext l
  simp only [pull_apply,pad,List.all_map,e,g]

def eta (n : ℕ) : Map (K n) (loop (K (n+1))) where
  app x := ⟨⟨AS.d (pad x.1),(pad_len x.2.1).d,d_d _⟩,Subtype.ext (by
    change pull some (AS.d (pad x.1)) = 0
    rw [← d_pull,pad_some,x.2.2])⟩
  base := by
    intro X
    refine Subtype.ext (Subtype.ext ?_)
    change AS.d (pad (0 : Co X F₂)) = 0
    rw [show pad (0 : Co X F₂) = 0 by funext l; simp [pad],d_zero]
  natural f x := Subtype.ext (Subtype.ext (by
    change AS.d (pad (pull f x.1)) = pull (Option.map f) (AS.d (pad x.1))
    rw [pad_nat,d_pull]))

theorem eta_fund (n : ℕ) : rest (eta n) (trace (fund (n+1))) = fund n := by
  apply op_ext
  intro X x
  rw [eval_rest,eval_trace,eval_fund,eval_fund]
  change pull some (front none (AS.d (pad x.1))) = x.1
  have e : front none (pad x.1) = 0 := by
    funext l; simp [pad]
  rw [front_d,e,d_zero,sub_zero,pad_some]

def down (n : ℕ) : Classes (K (n+1)) →ₗ[F₂] Classes (K n) :=
  (res (eta n)).comp (sigma _)

theorem down_word (n : ℕ) (u : List ℕ) :
    rest (eta n) (trace (Index.letter (n+1) u).op) = (Index.letter n u).op := by
  induction u with
  | nil => exact eta_fund n
  | cons i u ih =>
    have h := (Index.letter (n+1) u).cycle
    rw [Index.weight,show n+1+u.sum=n+u.sum+1 by omega] at h
    change rest _ (trace (square (Index.letter (n+1) u).wt i (Index.letter (n+1) u).op)) =
      square (Index.letter n u).wt i (Index.letter n u).op
    rw [Index.weight,Index.weight,show n+1+u.sum=n+u.sum+1 by omega,trace_square h.dim h.red,
      rest_square,ih]

theorem down_atom (n : ℕ) (u : List ℕ) :
    down n (Index.atom (n+1) u) = Index.atom n u := by
  rw [down,LinearMap.comp_apply,Index.atom,sigma_cls (Index.letter _ _).cycle.red,
    res_cls,down_word]; rfl

end Barratt.Sym

end

/-! Isolate one ordinary Adem relation by first specializing
the symmetric relation to a high degree. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U B E P : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {p : Cover E B} {f : Raw S B} {g : Raw T B} {r : Raw U B}

namespace Adem
open AS.Quad (factor coeff coeff_small bin_mod bin_neg coeff_zero)
variable {a b s : ℕ}

def amount (a b s : ℕ) := if 2*s ≤ a then AS.Quad.coeff (b-1-s) (a-2*s) else 0

theorem upper_index (g : a < 2*b) (e : n = b-1+2^m) (h : a+b < 2^m)
    (hs : s ≤ a+b) :
    factor n (n-b) s = if s = b then 1 else 0 := by
  unfold factor
  by_cases q : s = b
  · subst s; rw [if_pos le_rfl,if_pos rfl,Nat.sub_self,coeff_zero]
  rw [if_neg q]
  split
  · rw [show n-s=2^m-1-(s-b) by omega,show n-b-(2^m-1-(s-b))=s-b by omega]
    exact bin_neg (by omega) (by omega)
  · rfl

theorem lower_index (g : a < 2*b) (e : n = b-1+2^m) (h : a+b < 2^m)
    (hs : s ≤ a+b) : factor n (2*n-a) s = amount a b s := by
  unfold factor amount
  rw [if_pos (by omega : n-s ≤ 2*n-a)]
  by_cases q : 2*s ≤ a
  · rw [if_pos q]
    have r : AS.Quad.coeff (n-s) (2*n-a-(n-s)) = AS.Quad.coeff (n-s) (a-2*s) := by
      unfold AS.Quad.coeff
      rw [Nat.choose_symm_of_eq_add (show n-s=2*n-a-(n-s)+(a-2*s) by omega)]
    rw [r,show n-s=b-1-s+2^m by omega,bin_mod _ (by omega)]
  · rw [if_neg q]; exact coeff_small (by omega)

theorem high_adem {u : Op S} (hc : Cycle n u) (g : a < 2*b)
    (e : n = b-1+2^m) (h : a+b < 2^m) :
    cls (square (n+b) a (square n b u)) =
      ∑ i ∈ Finset.range (a+b+1), amount a b i • cls (composed n (a+b) i u) := by
  have t := symmetric_relation hc (p := n-b) (q := 2*n-a) (t := a+b) (by omega)
  rw [relation,relation] at t
  have q : ∀ i ∈ Finset.range (a+b+1), partTerm n (a+b) (n-b) i u =
      if i = b then cls (square (n+b) a (square n b u)) else 0 := by
    intro i hi
    have := Finset.mem_range.mp hi
    rw [partTerm,upper_index g e h (by omega)]
    split
    · subst i; rw [one_smul,composed,Nat.add_sub_cancel]
    · rw [zero_smul,map_zero]
  rw [Finset.sum_congr rfl q,Finset.sum_ite_eq',if_pos (by simp)] at t
  refine t.trans (Finset.sum_congr rfl ?_)
  intro s hs
  rw [partTerm,lower_index g e h (by have := Finset.mem_range.mp hs; omega),map_smul]

end Adem

end Barratt.Sym

end

/-! Ordinary Adem relations for all input degrees, including
unstable degree combinations. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U B E P : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {p : Cover E B} {f : Raw S B} {g : Raw T B} {r : Raw U B}

namespace Adem

variable {a b : ℕ}

def product (n a b : ℕ) := Index.atom n [a,b]
theorem product_co (n a b : ℕ) :
    product n a b = cls (square (n+b) a (square n b (fund n))) := rfl
@[simp] theorem down_product (n a b : ℕ) : down n (product (n+1) a b) = product n a b :=
  down_atom _ _

def Formula (n a b : ℕ) :=
  product n a b = ∑ i ∈ Finset.range (a+b+1), amount a b i • product n (a+b-i) i

theorem lower_formula (g : Formula (n+1) a b) : Formula n a b := by
  unfold Formula at *
  have e := congrArg (down n) g
  simpa only [down_product,map_sum,map_smul] using e

theorem formula (n : ℕ) (g : a < 2*b) : Formula n a b := by
  let r := n+a+b
  let m := b-1+2^r
  have p : r < 2^r := by
    clear m
    clear_value r
    induction r with
    | zero => decide
    | succ r ih => rw [pow_succ]; omega
  have e : n ≤ m := by unfold m; unfold r at *; omega
  suffices Formula m a b by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le e
    rw [hk] at this
    clear hk
    induction k with
    | zero => exact this
    | succ k ih => exact ih (lower_formula this)
  exact high_adem (fund_cycle m) g (m := r) rfl (by unfold r at *; omega)

theorem ordinary {u : Op S} (h : Cycle n u) (g : a < 2*b) :
    cls (square (n+b) a (square n b u)) =
      ∑ i ∈ Finset.range (a+b+1), amount a b i • cls (composed n (a+b) i u) := by
  have e := formula n g
  unfold Formula at e
  have t := congrArg (res (classify h)) e
  simpa only [map_sum,map_smul,product_co,res_cls,rest_square,classify_fund,composed] using t

end Adem

end Barratt.Sym

end
