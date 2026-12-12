import Barratt.Steenrod.Columns
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Lucas' test for a nonzero coefficient in a short Adem sum. -/
noncomputable section
namespace Barratt.Steen
open AS

open AS.Quad

theorem bit_step (n k : ℕ) :
    oddBin n k = true ↔ (k%2 ≤ n%2 ∧ oddBin (n/2) (k/2) = true) := by
  simp only [oddBin,beq_iff_eq]
  constructor
  · intro h
    constructor
    · have e := congrArg (fun z : ℕ => z.testBit 0) h
      change (n &&& k).testBit 0 = k.testBit 0 at e
      rw [Nat.testBit_and,Nat.testBit_zero,Nat.testBit_zero] at e
      by_cases q : k%2=1
      · simp [q] at e; omega
      omega
    · apply Nat.eq_of_testBit_eq
      intro i
      have e := congrArg (fun z : ℕ => z.testBit (i+1)) h
      change (n &&& k).testBit (i+1) = k.testBit (i+1) at e
      rw [Nat.testBit_and,Nat.testBit_add_one,Nat.testBit_add_one] at e
      rwa [Nat.testBit_and]
  · rintro ⟨p,q⟩
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases i with
    | zero =>
      by_cases t : k%2 = 1
      · simp [Nat.testBit_zero,t,show n%2 = 1 by omega]
      · simp [Nat.testBit_zero,t]
    | succ i => rw [Nat.testBit_succ,Nat.testBit_succ,← Nat.testBit_and,q]

theorem test_bin (n k : ℕ) : coeff n k = if oddBin n k then 1 else 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases g : n = 0
    · subst n
      cases k with
      | zero => rw [coeff_zero]; rfl
      | succ k => simp [oddBin,coeff_small (Nat.succ_pos k)]
    rw [if_congr (bit_step n k) rfl rfl]
    obtain ⟨x,hx⟩ : ∃ x, n=2*x ∨ n=2*x+1 := ⟨n/2,by omega⟩
    obtain ⟨y,hy⟩ : ∃ y, k=2*y ∨ k=2*y+1 := ⟨k/2,by omega⟩
    have e := ih x (by omega) y
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
      simp only [bin_even,bin_even_odd,bin_odd,bin_odd_odd,e,
        show 2*x/2=x by omega,show 2*y/2=y by omega,show (2*x+1)/2=x by omega,
        show (2*y+1)/2=y by omega,show 2*x%2=0 by omega,show 2*y%2=0 by omega,
        show (2*x+1)%2=1 by omega,show (2*y+1)%2=1 by omega] <;> simp

open Sym.Adem

theorem short_sum {U : Type} [AddCommGroup U] [Module F₂ U] (a b : ℕ) (f : ℕ → U) :
    ∑ i ∈ Finset.range (a+b+1), amount a b i • f i =
      ∑ i ∈ Finset.range (a/2+1), if oddBin (b-1-i) (a-2*i) then f i else 0 := by
  have t : Finset.range (a/2+1) ⊆ Finset.range (a+b+1) := Finset.range_mono (by omega)
  rw [← Finset.sum_subset t (f := fun i => amount a b i • f i) (by
    intro i _ hi
    rw [Finset.mem_range] at hi
    rw [amount,if_neg (by omega),zero_smul])]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [amount,if_pos (by omega),test_bin]
  split <;> simp

end Barratt.Steen

end

/-! A partially defined additive map over the prime field extends
to an ambient linear map. No choice of extension affects its value on
the specified subspace. -/
noncomputable section
namespace Barratt.Steen
open AS

variable {U V W : Type} [AddCommGroup U] [Module F₂ U]
  [AddCommGroup V] [Module F₂ V] [AddCommGroup W] [Module F₂ W]
variable {D : Action U} {E : Action V} {F : Action W} {x y : U}
variable {b : Book} {t d n m a i j k v w N : ℕ} {u z : List ℕ}

theorem extend_graph (R : U → V → Prop) (z : R 0 0)
    (a : ∀ {x y u v}, R x u → R y v → R (x+y) (u+v))
    (d : ∀ {u}, R 0 u → u = 0) : ∃ f : U →ₗ[F₂] V, ∀ {x u}, R x u → f x = u := by
  let L : Submodule F₂ U := {
    carrier := {x | ∃ v, R x v}
    zero_mem' := ⟨_,z⟩
    add_mem' := by
      rintro x y ⟨v,hv⟩ ⟨u,hu⟩
      exact ⟨_,a hv hu⟩
    smul_mem' := by
      rintro c x ⟨v,hv⟩
      rcases Sym.binary c with rfl | rfl
      · rw [zero_smul]; exact ⟨_,z⟩
      · rw [one_smul]; exact ⟨_,hv⟩ }
  have uniq {x u v} (h : R x u) (g : R x v) : u = v := by
    have e := a h g
    rw [dup] at e
    exact add_right_cancel ((d e).trans (dup v).symm)
  choose q hq using fun x : L => (show ∃ v, R x v from x.property)
  let f : L →ₗ[F₂] V := {
    toFun := q
    map_add' := fun x y => uniq (hq (x+y)) (a (hq x) (hq y))
    map_smul' := by
      intro c x
      change q (c • x) = c • q x
      rcases Sym.binary c with rfl | rfl
      · rw [zero_smul,zero_smul]; exact uniq (hq 0) z
      · rw [one_smul,one_smul] }
  obtain ⟨g,hg⟩ := f.exists_extend
  refine ⟨g,?_⟩
  intro x u hu
  let y : L := ⟨x,u,hu⟩
  exact (DFunLike.congr_fun hg y).trans (uniq (hq y) hu)

theorem descend_binary {p : ℕ → U} {q : ℕ → V} (hp : Binary p) (hq : Binary q) (n : ℕ)
    (d : ∀ v < 2^n, p v = 0 → q v = 0) :
    ∃ f : U →ₗ[F₂] V, ∀ v < 2^n, f (p v) = q v := by
  obtain ⟨f,hf⟩ := extend_graph (fun x y => ∃ v < 2^n, p v = x ∧ q v = y)
    ⟨0,by positivity,hp.1,hq.1⟩ (by
      rintro _ _ _ _ ⟨v,hv,rfl,rfl⟩ ⟨w,hw,rfl,rfl⟩
      exact ⟨_,Nat.xor_lt_two_pow hv hw,hp.2 _ _,hq.2 _ _⟩) (by
      rintro _ ⟨v,hv,e,rfl⟩
      exact d _ hv e)
  exact ⟨f,fun v hv => hf ⟨v,hv,rfl,rfl⟩⟩

namespace Space

open Sym
variable {S : Obj} {z : Op S}

theorem sq_exists (S : Obj) (n a : ℕ) :
    ∃ f : Classes S →ₗ[F₂] Classes S, ∀ {u}, Cycle n u → f (cls u) = cls (square n a u) := by
  obtain ⟨f,hf⟩ := extend_graph
    (fun x y : Classes S => ∃ u, Cycle n u ∧ cls u = x ∧ cls (square n a u) = y)
    ⟨0,Cycle.zero S n,map_zero _,by
      have g := (Cycle.zero S n).cls_add_sq (Cycle.zero S n) a
      rw [zero_add,dup] at g
      exact g⟩ (by
      rintro _ _ _ _ ⟨u,hu,rfl,rfl⟩ ⟨v,hv,rfl,rfl⟩
      exact ⟨u+v,hu.add hv,map_add _ _ _,hu.cls_add_sq hv a⟩) (by
      rintro _ ⟨u,hu,e,rfl⟩
      have t := (Cycle.zero S n).cls_add_sq (Cycle.zero S n) a
      rw [zero_add,dup] at t
      exact (hu.congr_sq (Cycle.zero S n) (e.trans (map_zero cls).symm) a).trans t)
  exact ⟨f,fun {u} hu => hf ⟨u,hu,rfl,rfl⟩⟩

def op (S : Obj) (n a : ℕ) := (sq_exists S n a).choose

theorem op_cycle (h : Cycle n z) (a : ℕ) : op S n a (cls z) = cls (square n a z) :=
  (sq_exists S n a).choose_spec h

def action (S : Obj) (r : ℕ) : Action (Classes S) where
  part n := group S (r+n)
  sq n := op S (r+n)
  idSq := by
    rintro n _ ⟨z,h,rfl⟩
    rw [op_cycle h,h.identity_sq]
  raise := by
    rintro n _ ⟨z,h,rfl⟩ i
    rw [op_cycle h,← add_assoc]
    exact (h.square i).mem
  relation := by
    rintro n _ ⟨z,h,rfl⟩ a c e
    rw [← add_assoc,op_cycle h,op_cycle (h.square _),Adem.ordinary h e,short_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← add_assoc,op_cycle h,op_cycle (h.square _)]
    rfl

end Space

end Barratt.Steen

end

/-! A free left module on one generator, realized in the linear
range by the cohomology of a universal cocycle object. -/
noncomputable section
namespace Barratt.Steen
open AS

variable {U V W : Type} [AddCommGroup U] [Module F₂ U]
  [AddCommGroup V] [Module F₂ V] [AddCommGroup W] [Module F₂ W]
variable {D : Action U} {E : Action V} {F : Action W} {x y : U}
variable {b : Book} {t d n m a i j k v w N : ℕ} {u z : List ℕ}

namespace Space
open Sym

def line (n : ℕ) := action (K n) n
def gen (n : ℕ) := cls (fund n)
theorem gen_mem (n : ℕ) : gen n ∈ (line n).part 0 := (fund_cycle _).mem

theorem run_gen (n : ℕ) (u : List ℕ) : (line n).run 0 u (gen n) = Index.atom n u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [Action.run_cons,ih,zero_add]
    change op (K n) (n+u.sum) a (cls (Index.letter n u).op) =
      cls (square (Index.letter n u).wt a (Index.letter n u).op)
    have h := (Index.letter n u).cycle
    rw [Index.weight] at h ⊢
    rw [op_cycle h]

def code (b : Book) (n d v : ℕ) := (line n).read b 0 d (gen n) v
theorem code_binary (b : Book) (n d : ℕ) : Binary (code b n d) := Action.binary ..
theorem code_part (h : Good b N) (e : d ≤ N) (n v : ℕ) :
    code b n d v ∈ (line n).part d := by
  have t := Action.read_part h e (gen_mem n) v
  rwa [zero_add] at t

theorem code_single (h : Good b N) (e : d ≤ N) (r : Place b d i u) (n : ℕ) :
    code b n d (2^i) = Index.atom n u := by rw [code,Action.single _ h e r,run_gen]

theorem code_inj (h : Good b N) (e : d ≤ N) (l : d < n)
    (hv : v < 2 ^ b.dim d) (z : code b n d v = 0) : v = 0 := by
  classical
  let s := (Finset.range (b.dim d)).image (word b d)
  let c := fun u : List ℕ =>
    if ∃ i < b.dim d, word b d i = u ∧ v.testBit i = true then (1:F₂) else 0
  have uniq {i j : ℕ} (a : i < b.dim d) (g : j < b.dim d)
      (w : word b d i = word b d j) : i = j := by
    have r := h.loc e a
    rw [w] at r
    exact r.uniqueIndex (h.loc e g)
  have cond : ∀ u ∈ s, Index.Valid n u ∧ n+u.sum = n+d := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    have t := h.loc e (Finset.mem_range.mp hi)
    exact ⟨t.admits l.le,by rw [t.total]⟩
  have den : ∑ u ∈ s, c u • Index.atom n u = 0 := by
    unfold s
    rw [Finset.sum_image (by
      intro i hi j hj
      exact uniq (Finset.mem_range.mp hi) (Finset.mem_range.mp hj))]
    refine Eq.trans ?_ z
    unfold code Action.read vec
    apply Finset.sum_congr rfl
    intro i hi
    have p := Finset.mem_range.mp hi
    have t : (∃ j < b.dim d, word b d j = word b d i ∧ v.testBit j = true) ↔
        v.testBit i = true := by
      constructor
      · rintro ⟨j,hj,hji,hv⟩
        rwa [← uniq hj p hji]
      · exact fun g => ⟨i,p,rfl,g⟩
    simp only [c,t,run_gen]
    split <;> simp
  have q := Index.independent s n (n+d) (by omega) cond c den
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  by_cases p : i < b.dim d
  · have g := q _ (Finset.mem_image_of_mem (word b d) (Finset.mem_range.mpr p))
    by_contra t
    have r : v.testBit i = true := by simpa using t
    exact one_ne_zero ((if_pos (show ∃ j < b.dim d, word b d j = word b d i ∧ v.testBit j = true
      from ⟨i,p,rfl,r⟩)).symm.trans g)
  exact bit_none hv (by omega)

theorem code_surj (h : Good b N) (e : d ≤ N) (l : d < n) {x : Classes (K n)}
    (p : x ∈ (line n).part d) : ∃ v < 2^b.dim d, code b n d v = x := by
  obtain ⟨u,hu,rfl⟩ := p
  apply Index.induct_atoms (n := n) (k := n+d) (P := fun x => ∃ v < 2^b.dim d, code b n d v = x)
    ⟨0,by positivity,(code_binary ..).1⟩ _ _ (by omega) hu
  · rintro _ _ ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩
    exact ⟨_,Nat.xor_lt_two_pow hv hw,(code_binary ..).2 v w⟩
  · intro a ha ea
    obtain ⟨i,hi⟩ := locate b ha
    rw [show a.sum=d by omega] at hi
    exact ⟨2^i,Nat.pow_lt_pow_right (by decide) (h.index e hi),code_single h e hi n⟩

end Space

end Barratt.Steen

end

/-! Products of graded actions, including the free modules in a
finite range. -/
noncomputable section
namespace Barratt.Steen
open AS

variable {U V W : Type} [AddCommGroup U] [Module F₂ U]
  [AddCommGroup V] [Module F₂ V] [AddCommGroup W] [Module F₂ W]
variable {D : Action U} {E : Action V} {F : Action W} {x y : U}
variable {b : Book} {t d n m a i j k v w N : ℕ} {u z : List ℕ}

namespace Action

def empty (U : Type) [AddCommGroup U] [Module F₂ U] : Action U where
  part _ := ⊥
  sq _ _ := 0
  idSq := by intro n x h; rw [Submodule.mem_bot] at h; rw [h,map_zero]
  raise := by intro n x _ i; exact Submodule.zero_mem _
  relation := by intros; simp

def shift (D : Action U) (t : ℕ) : Action U where
  part n := if t ≤ n then D.part (n-t) else ⊥
  sq n := D.sq (n-t)
  idSq := by
    intro n x h
    split at h
    · exact D.idSq h
    rw [Submodule.mem_bot] at h; rw [h,map_zero]
  raise := by
    intro n x h i
    split at h
    · rw [if_pos (by omega),show n+i-t = n-t+i by omega]
      exact D.raise h _
    rw [Submodule.mem_bot] at h; rw [h,map_zero]
    exact Submodule.zero_mem _
  relation := by
    intro n x h a c p
    split at h
    · rw [show n+c-t = n-t+c by omega,D.relation h p]
      apply Finset.sum_congr rfl
      intro i _
      rw [show n+i-t = n-t+i by omega]
    rw [Submodule.mem_bot] at h
    simp [h]

def family {ι : Type} (f : ι → Action U) : Action (ι → U) where
  part t := Submodule.pi Set.univ (fun i => (f i).part t)
  sq t a := LinearMap.pi fun i => ((f i).sq t a).comp (LinearMap.proj i)
  idSq := by
    intro n x h
    funext i; exact (f i).idSq (h i (Set.mem_univ _))
  raise := by
    intro n x h a i _
    exact (f i).raise (h i (Set.mem_univ _)) _
  relation := by
    intro n x h a c p
    funext i
    simp only [Finset.sum_apply,ite_apply,Pi.zero_apply,LinearMap.pi_apply,LinearMap.comp_apply,
      LinearMap.proj_apply]
    exact (f i).relation (h i (Set.mem_univ _)) p

theorem mem_family {ι : Type} {f : ι → Action U} {v : ι → U} :
    v ∈ (family f).part t ↔ ∀ i, v i ∈ (f i).part t :=
  ⟨fun h i => h i (Set.mem_univ _),fun h i _ => h i⟩

end Action

namespace Free
open Space

abbrev A := Sym.Classes (Sym.K 64)
abbrev Pack := ℕ → A

def strand (l : Frame) (i : ℕ) : Action A :=
  match l[i]? with
  | none => .empty A
  | some g => (line 64).shift g.1

def system (l : Frame) : Action Pack := .family (strand l)
def drop (x : Pack) : Pack := fun i => x (i+1)

variable {l : Frame} {g : ℕ × ℕ} {u : Pack}

theorem mem_nil : u ∈ (system []).part t ↔ u = 0 := by
  rw [system,Action.mem_family]
  constructor
  · intro h
    funext i
    have q := h i
    simp [strand,Action.empty] at q
    exact q
  · rintro rfl i; exact Submodule.zero_mem _

theorem mem_cons :
    u ∈ (system (g::l)).part t ↔
      u 0 ∈ ((line 64).shift g.1).part t ∧ drop u ∈ (system l).part t := by
  simp only [system,Action.mem_family]
  constructor
  · intro h
    exact ⟨h 0,fun i => h (i+1)⟩
  · rintro ⟨p,q⟩ (_|i)
    · exact p
    exact q i

theorem eq {x y : Pack} (h : x 0 = y 0) (g : drop x = drop y) : x = y := by
  funext i; cases i with
  | zero => exact h
  | succ i => exact congrFun g i

def join (x : A) (y : Pack) : Pack
  | 0 => x
  | i+1 => y i

@[simp] theorem head_join (x : A) (y : Pack) : join x y 0 = x := rfl
@[simp] theorem drop_join (x : A) (y : Pack) : drop (join x y) = y := rfl

theorem sq_head (g : ℕ × ℕ) (l : Frame) (t a : ℕ) (x : Pack) :
    (system (g::l)).sq t a x 0 = (line 64).sq (t-g.1) a (x 0) := rfl
theorem sq_tail (g : ℕ × ℕ) (l : Frame) (t a : ℕ) (x : Pack) :
    drop ((system (g::l)).sq t a x) = (system l).sq t a (drop x) := rfl

end Free

end Barratt.Steen

end
