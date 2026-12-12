import Barratt.Steenrod.Certificates.Data
import Barratt.Sym.Ordinary

/-! Interpretation of binary vectors over an arbitrary module over
the two-element field. -/
noncomputable section
namespace Barratt.Steen
open AS

variable {U V : Type} [AddCommGroup U] [Module F₂ U] [AddCommGroup V] [Module F₂ V]
variable {b : Book} {t d n m a i j k v w : ℕ}

theorem every_iff {p : ℕ → Bool} : every n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h,g⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with q|rfl
      · exact g i q
      · exact h
    · intro h
      exact ⟨h n (by omega),fun i hi => h i (by omega)⟩

theorem dup (x : U) : x+x = 0 := by
  have e : (1:F₂)+1 = 0 := by decide
  simpa only [add_smul,one_smul,zero_smul] using congrArg (fun c : F₂ => c • x) e

def vec (n : ℕ) (f : ℕ → U) (v : ℕ) :=
  ∑ i ∈ Finset.range n, if v.testBit i then f i else 0

def Binary (f : ℕ → U) := f 0 = 0 ∧ ∀ x y, f (x ^^^ y) = f x + f y

omit [Module F₂ U] in
@[simp] theorem vec_zero (n : ℕ) (f : ℕ → U) : vec n f 0 = 0 := by simp [vec]

theorem vec_binary (n : ℕ) (f : ℕ → U) : Binary (vec n f) := by
  refine ⟨vec_zero ..,?_⟩
  intro x y
  rw [vec,vec,vec,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> simp [dup]

omit [Module F₂ U] in
theorem vec_one (f : ℕ → U) (h : i < n) : vec n f (2^i) = f i := by
  simp [vec,Nat.testBit_two_pow,h]

omit [Module F₂ U] in
theorem vec_congr {f g : ℕ → U} (h : ∀ i < n, f i = g i) (v : ℕ) :
    vec n f v = vec n g v := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

theorem vec_map (φ : U →ₗ[F₂] V) (n : ℕ) (f : ℕ → U) (v : ℕ) :
    φ (vec n f v) = vec n (fun i => φ (f i)) v := by
  simp only [vec,map_sum,apply_ite φ,map_zero]

theorem bit_none (h : v < 2^n) (g : n ≤ i) : v.testBit i = false := by
  have a : v < 2^i := h.trans_le (Nat.pow_le_pow_right (by decide) g)
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt a]; rfl

omit [Module F₂ U] in
theorem vec_pad (f : ℕ → U) (h : v < 2^n) (g : n ≤ m) : vec m f v = vec n f v := by
  symm
  apply Finset.sum_subset (Finset.range_mono g)
  intro i _ hi
  rw [bit_none h (by simpa using hi)]
  rfl

omit [Module F₂ U] in
theorem vec_split (n m : ℕ) (f : ℕ → U) (v : ℕ) :
    vec (n+m) f v = vec n f (v % 2^n) + vec m (fun i => f (n+i)) (v >>> n) := by
  simp only [vec,Finset.sum_range_add,Nat.testBit_shiftRight]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp [Nat.testBit_mod_two_pow,Finset.mem_range.mp hi]

theorem shr_short (h : v < 2^(n+m)) : v >>> n < 2^m := by
  rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by positivity),← pow_add,add_comm]
  exact h

omit [Module F₂ U] in
theorem binary_bits {f : ℕ → U} (hf : Binary f) (p : ℕ → ℕ) (h : v < 2^(2^k)) (i : ℕ) :
    f (applyBits k i v p) = vec (2^k) (fun j => f (p (i+j))) v := by
  induction k generalizing i v with
  | zero =>
    rw [pow_zero] at h ⊢
    rcases (show v=0 ∨ v=1 by omega) with rfl|rfl
    · rw [applyBits,if_pos rfl,hf.1,vec_zero]
    · simp [applyBits,vec]
  | succ k ih =>
    rw [applyBits]
    by_cases z : v = 0
    · rw [z,if_pos rfl,hf.1,vec_zero]
    rw [if_neg z,hf.2,pow_succ,mul_two,vec_split]
    rw [pow_succ,mul_two] at h
    rw [ih (Nat.mod_lt _ (by positivity)),ih (shr_short h)]
    simp only [add_assoc]

omit [Module F₂ U] in
theorem binary_if {f : ℕ → U} (h : Binary f) (n : ℕ) (p : ℕ → ℕ) :
    f (addIf n p) = ∑ i ∈ Finset.range n, f (p i) := by
  induction n with
  | zero => simp [addIf,h.1]
  | succ n ih => rw [addIf,h.2,ih,Finset.sum_range_succ,add_comm]

end Barratt.Steen

end

/-! The table indices enumerate all admissible sequences and give
different indices to different words. -/
noncomputable section
namespace Barratt.Steen
open AS

open Sym.Index
variable {b : Book} {t d n m a i j k v w N : ℕ} {u z : List ℕ}

structure Good (b : Book) (N : ℕ) : Prop where
  bound : N < 64
  dims : ∀ t ≤ N, b.verifyDim t = true
  heads : ∀ t ≤ N, b.verifyHeads t = true
  ops : ∀ t ≤ N, b.verifyOp t = true

inductive Place (b : Book) : ℕ → ℕ → List ℕ → Prop
  | start : Place b 0 0 []
  | next {d i : ℕ} {u : List ℕ} {a : ℕ} : Place b d i u → 0 < a → 2*first u ≤ a →
      Place b (d+a) (b.lim (d+a) (a-1)+i) (a::u)

theorem Place.total (h : Place b d i u) : u.sum = d := by
  induction h with
  | start => rfl
  | next _ _ _ ih => rw [List.sum_cons,ih,add_comm]

theorem Place.admits (h : Place b d i u) (g : d ≤ n) : Valid n u := by
  induction h with
  | start => exact .nil _
  | next _ a c ih => exact ⟨a,c,by omega,ih (by omega)⟩

theorem Place.uniqueIndex (h : Place b d i u) (g : Place b m j u) : i = j := by
  induction h generalizing j m with
  | start => cases g; rfl
  | @next d i u a h p q ih =>
    cases g with
    | next g _ _ => rw [ih g,← g.total,h.total]

theorem locate (b : Book) (h : Valid n u) : ∃ i, Place b u.sum i u := by
  induction u with
  | nil => exact ⟨0,.start⟩
  | cons a u ih =>
    obtain ⟨i,hi⟩ := ih h.2.2.2
    rw [List.sum_cons,add_comm]
    exact ⟨_,hi.next h.1 h.2.1⟩

theorem Book.dim_lt (b : Book) (d : ℕ) : b.dim d < 256 :=
  Nat.mod_lt _ (by decide : 0 < 2^8)

namespace Good

theorem at_zero (h : Good b N) (e : t ≤ N) : b.lim t 0 = if t=0 then 1 else 0 := by
  have g := h.dims t e
  rw [Book.verifyDim,Bool.and_eq_true,beq_iff_eq] at g
  exact g.1

theorem dim0 (h : Good b N) : b.dim 0 = 1 := h.at_zero (Nat.zero_le _)

theorem rise (h : Good b N) (e : t ≤ N) (p : 0 < a) (q : a ≤ t) :
    b.lim t a = b.lim t (a-1) + b.cut (t-a) (a/2) := by
  have g := h.dims t e
  rw [Book.verifyDim,Bool.and_eq_true,every_iff] at g
  have z := g.2 (a-1) (by omega)
  rwa [beq_iff_eq,show a-1+1=a by omega] at z

theorem lim_mono (h : Good b N) (e : t ≤ N) (p : i ≤ j) (q : j ≤ t) :
    b.lim t i ≤ b.lim t j := by
  induction p with
  | refl => exact le_rfl
  | @step j p ih =>
    rw [h.rise e (by omega) q,Nat.succ_sub_one]
    exact (ih (by omega)).trans (Nat.le_add_right ..)

theorem within (h : Good b N) (e : d ≤ N) (r : Place b d i u) (p : first u ≤ a) :
    i < b.cut d a := by
  induction r generalizing a with
  | start =>
    rw [Book.cut,min_eq_right (Nat.zero_le _)]
    change 0 < b.dim 0
    rw [h.dim0]; decide
  | @next t j z k g c f ih =>
    change k ≤ a at p
    have q := h.lim_mono e (show k ≤ min a (t+k) by omega) (min_le_right ..)
    apply lt_of_lt_of_le _ q
    rw [h.rise e c (by omega),Nat.add_sub_cancel]
    exact Nat.add_lt_add_left (ih (by omega) (show first z ≤ k/2 by omega)) _

theorem index (h : Good b N) (e : d ≤ N) (r : Place b d i u) : i < b.dim d := by
  have g := h.within e r le_rfl
  exact g.trans_le (h.lim_mono e (min_le_right ..) le_rfl)

theorem decode (h : Good b N) (e : d+a ≤ N) (r : Place b d i u) (p : 0 < a)
    (q : 2*first u ≤ a) :
    b.decode (d+a) (b.lim (d+a) (a-1)+i) = a + 64*i := by
  have g := h.heads _ e
  rw [Book.verifyHeads,every_iff] at g
  have z := g (a-1) (by omega)
  simp only [show a-1+1=a by omega,Nat.add_sub_cancel,every_iff] at z
  exact beq_iff_eq.mp (z i (h.within (by omega) r (by omega)))

end Good

end Barratt.Steen

end

/-! Recovering the complete word from a bounded table index. -/
noncomputable section
namespace Barratt.Steen

open Sym.Index
variable {b : Book} {t d n m a i j k v w N : ℕ} {u z : List ℕ}

namespace Good

theorem by_limit (h : Good b N) (e : d ≤ N) (p : a ≤ d) (q : i < b.lim d a) :
    ∃ u, Place b d i u ∧ first u ≤ a := by
  induction d using Nat.strong_induction_on generalizing a i with
  | h d ih =>
    induction a with
    | zero =>
      rw [h.at_zero e] at q
      split at q
      · subst d; rw [show i=0 by omega]; exact ⟨[],.start,le_rfl⟩
      · omega
    | succ a iha =>
      by_cases z : i < b.lim d a
      · obtain ⟨u,hu,gu⟩ := iha (by omega) z
        exact ⟨u,hu,by omega⟩
      rw [h.rise e (by omega) p,Nat.add_sub_cancel,Book.cut] at q
      obtain ⟨u,hu,gu⟩ := ih (d-(a+1)) (by omega) (by omega) (min_le_right ((a+1)/2) _)
        (i := i-b.lim d a) (by omega)
      have t := hu.next (a := a+1) (by omega) (by omega)
      rw [Nat.sub_add_cancel p,Nat.add_sub_cancel,Nat.add_sub_of_le (by omega)] at t
      exact ⟨_,t,le_rfl⟩

theorem existence (h : Good b N) (e : d ≤ N) (q : i < b.dim d) :
    ∃ u, Place b d i u := (h.by_limit e le_rfl q).imp fun _ h => h.1

theorem unique (h : Good b N) (e : d ≤ N) (r : Place b d i u) (s : Place b m j z)
    (hd : d = m) (hi : i = j) : u = z := by
  induction r generalizing m j z with
  | start =>
    cases s with
    | start => rfl
    | next _ p _ => omega
  | @next d i u a r p q ih =>
    cases s with
    | start => omega
    | @next m j z c s t v =>
      have x := h.decode e r p q
      have y := h.decode (show m+c ≤ N by omega) s t v
      rw [hi,hd,y] at x
      have := h.bound
      obtain rfl : a = c := by omega
      exact congrArg (List.cons a) (ih (by omega) s (by omega) (by omega))

end Good

open scoped Classical in
def word (b : Book) (d i : ℕ) :=
  if h : ∃ u, Place b d i u then h.choose else []

theorem Good.loc (h : Good b N) (e : d ≤ N) (q : i < b.dim d) :
    Place b d i (word b d i) := by
  have g := h.existence e q
  rw [word,dif_pos g]
  exact g.choose_spec

theorem Place.read (r : Place b d i u) (h : Good b N) (e : d ≤ N) : word b d i = u :=
  h.unique e (h.loc e (h.index e r)) r rfl rfl

end Barratt.Steen

end

/-! Graded left actions. The degree pieces are submodules of a common
ambient space, so shifts and cutoffs do not require type transports. -/
noncomputable section
namespace Barratt.Steen
open AS

structure Action (U : Type) [AddCommGroup U] [Module F₂ U] where
  part : ℕ → Submodule F₂ U
  sq : ℕ → ℕ → U →ₗ[F₂] U
  idSq : ∀ {n x}, x ∈ part n → sq n 0 x = x
  raise : ∀ {n x}, x ∈ part n → ∀ i, sq n i x ∈ part (n+i)
  relation : ∀ {n x}, x ∈ part n → ∀ {a c}, a < 2*c →
    sq (n+c) a (sq n c x) =
      ∑ i ∈ Finset.range (a/2+1), if oddBin (c-1-i) (a-2*i)
        then sq (n+i) (a+c-i) (sq n i x) else 0
variable {U V W : Type} [AddCommGroup U] [Module F₂ U]
  [AddCommGroup V] [Module F₂ V] [AddCommGroup W] [Module F₂ W]
variable {D : Action U} {E : Action V} {F : Action W} {x y : U}
variable {b : Book} {t d n m a i j k v w N : ℕ} {u z : List ℕ}

namespace Action

def run (D : Action U) (n : ℕ) : List ℕ → U →ₗ[F₂] U
  | [] => LinearMap.id
  | a::u => (D.sq (n+u.sum) a).comp (D.run n u)

@[simp] theorem run_nil (D : Action U) (n : ℕ) (x : U) : D.run n [] x = x := rfl
theorem run_cons (D : Action U) (n a : ℕ) (u : List ℕ) (x : U) :
    D.run n (a::u) x = D.sq (n+u.sum) a (D.run n u x) := rfl

theorem run_part (h : x ∈ D.part n) (u : List ℕ) : D.run n u x ∈ D.part (n+u.sum) := by
  induction u with
  | nil => exact h
  | cons a u ih =>
    rw [run_cons,List.sum_cons,show n+(a+u.sum)=n+u.sum+a by omega]
    exact D.raise ih a

def read (D : Action U) (b : Book) (n d : ℕ) (x : U) (v : ℕ) :=
  vec (b.dim d) (fun i => D.run n (word b d i) x) v

theorem binary (D : Action U) (b : Book) (n d : ℕ) (x : U) : Binary (D.read b n d x) :=
  vec_binary ..

theorem single (D : Action U) (h : Good b N) (e : d ≤ N)
    (r : Place b d i u) (n : ℕ) (x : U) : D.read b n d x (2^i) = D.run n u x := by
  rw [read,vec_one _ (h.index e r),r.read h e]

theorem read_part (h : Good b N) (e : d ≤ N) (g : x ∈ D.part n) (v : ℕ) :
    D.read b n d x v ∈ D.part (n+d) := by
  unfold read vec
  apply Submodule.sum_mem
  intro i hi
  split
  · have t := run_part g (word b d i)
    rwa [(h.loc e (Finset.mem_range.mp hi)).total] at t
  exact Submodule.zero_mem _

def Col (D : Action U) (b : Book) (n : ℕ) (x : U) (d a : ℕ) :=
  ∀ i < b.dim d, b.col d a i < 2^b.dim (d+a) ∧
    D.read b n (d+a) x (b.col d a i) = D.sq (n+d) a (D.run n (word b d i) x)

theorem apply_col (c : D.Col b n x d a) (hv : v < 2^b.dim d) :
    D.read b n (d+a) x (b.action d a v) = D.sq (n+d) a (D.read b n d x v) := by
  have g : b.dim d ≤ 2^8 := (b.dim_lt d).le
  rw [Book.action,binary_bits (D.binary _ _ _ _) _
    (hv.trans_le (Nat.pow_le_pow_right (by decide) g)),vec_pad _ hv g]
  unfold read
  rw [vec_map]
  apply vec_congr
  intro i hi
  rw [zero_add]
  exact (c i hi).2

end Action

end Barratt.Steen

end

/-! The table acts correctly on every graded left module satisfying
the Adem relations. Both recursive subproducts have smaller input weight. -/
noncomputable section
namespace Barratt.Steen
open AS

variable {U V W : Type} [AddCommGroup U] [Module F₂ U]
  [AddCommGroup V] [Module F₂ V] [AddCommGroup W] [Module F₂ W]
variable {D : Action U} {E : Action V} {F : Action W} {x y : U}
variable {b : Book} {t d n m a i j k v w N : ℕ} {u z : List ℕ}

variable {c : ℕ}

namespace Good

theorem initial (h : Good b N) (e : a ≤ N) (p : 0 < a) :
    b.col 0 a 0 = 2 ^ b.lim a (a-1) := by
  have g := h.ops _ e
  rw [Book.verifyOp,every_iff] at g
  have y := g (a-1) (by omega)
  simpa only [show a-1+1=a by omega,Nat.sub_self,if_true,beq_iff_eq] using y

theorem step (h : Good b N) (e : m+c+a ≤ N) (p : 0 < a) (q : 0 < c)
    (r : Place b m j u) (f : 2*Sym.Index.first u ≤ c) :
    b.col (m+c) a (b.lim (m+c) (c-1)+j) < 2 ^ b.dim (m+c+a) ∧
    b.col (m+c) a (b.lim (m+c) (c-1)+j) =
      if a < 2*c then b.reduction a c m j
      else 2 ^ (b.lim (m+c+a) (a-1)+(b.lim (m+c) (c-1)+j)) := by
  have g := h.ops _ e
  rw [Book.verifyOp,every_iff] at g
  have y := g (a-1) (by omega)
  simp only [show a-1+1=a by omega,Nat.add_sub_cancel,
    if_neg (show m+c≠0 by omega),every_iff] at y
  have z := y (c-1) (by omega)
  rw [show c-1+1=c by omega,Nat.add_sub_cancel] at z
  have t := z j (h.within (by omega) r (by omega))
  simpa only [Book.test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using t

end Good

namespace Action

theorem reduce (h : Good b N) (e : m+c+a ≤ N) (r : Place b m j u)
    (g : x ∈ D.part n) (p : a < 2*c)
    (ih : ∀ i < m+c, ∀ k, i+k ≤ N → D.Col b n x i k) :
    D.read b n (m+c+a) x (b.reduction a c m j) =
    D.sq (n+(m+c)) a (D.sq (n+m) c (D.run n u x)) := by
  have y := run_part g u
  rw [r.total] at y
  rw [← add_assoc n, D.relation y p,Book.reduction,binary_if (D.binary _ _ _ _)]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mem_range] at hs
  have z := ih m (by omega) s (by omega)
  have f := z j (h.index (by omega) r)
  rw [r.read h (by omega)] at f
  split
  · have t := apply_col (ih (m+s) (by omega) (a+c-s) (by omega)) f.1
    rw [show m+s+(a+c-s) = m+c+a by omega,f.2,← add_assoc n] at t
    exact t
  exact (D.binary ..).1

theorem columns (h : Good b N) (e : d+a ≤ N) (g : x ∈ D.part n) :
    D.Col b n x d a := by
  induction d using Nat.strong_induction_on generalizing a with
  | h d ih =>
    intro i hi
    have r := h.loc (show d ≤ N by omega) hi
    by_cases z : a = 0
    · subst a
      change d ≤ N at e
      rw [Book.col,if_pos rfl,Nat.add_zero,D.single h e r]
      have y := run_part g (word b d i)
      rw [r.total] at y
      exact ⟨Nat.pow_lt_pow_right (by decide) hi,(D.idSq y).symm⟩
    have p : 0 < a := by omega
    obtain ⟨u,hu⟩ := h.existence (show d ≤ N by omega) hi
    rw [hu.read h (by omega)]
    cases hu with
    | start =>
      rw [zero_add] at e ⊢
      have t := (Place.start (b := b)).next p (by exact Nat.zero_le _)
      rw [zero_add,Nat.add_zero] at t
      rw [h.initial e p,D.single h e t]
      exact ⟨Nat.pow_lt_pow_right (by decide) (h.index e t),rfl⟩
    | @next m j u c y q f =>
      have t := h.step e p q y f
      refine ⟨t.1,?_⟩
      rw [t.2,run_cons,y.total]
      split
      · exact reduce h e y g (by assumption) (@ih)
      · rename_i k
        have v := (y.next q f).next p (show 2*c ≤ a by omega)
        rw [D.single h e v,run_cons,run_cons,List.sum_cons,y.total,add_comm c m]

end Action

end Barratt.Steen

end
