import Barratt.Sym.Primary

/-! Admissible words of bounded excess. The entries are in
outermost-first order. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Index
variable {n m k i j d : ℕ} {u v w : List ℕ}

def first (u : List ℕ) := u.headD 0

def Valid (n : ℕ) : List ℕ → Prop
  | [] => True
  | i::u => 0 < i ∧ 2 * first u ≤ i ∧ i ≤ n+u.sum ∧ Valid n u

theorem Valid.nil (n : ℕ) : Valid n [] := trivial
theorem Valid.head (h : Valid n u) : first u ≤ n+(u.tail).sum := by
  cases u with
  | nil => exact Nat.zero_le _
  | cons i u => exact h.2.2.1

theorem Valid.mono (h : Valid n u) (g : n ≤ m) : Valid m u := by
  induction u with
  | nil => exact .nil _
  | cons i u ih =>
    exact ⟨h.1,h.2.1,h.2.2.1.trans (Nat.add_le_add_right g _),ih h.2.2.2⟩

theorem Valid.lower (h : Valid (n+1) u) (e : first u ≤ n+u.tail.sum) : Valid n u := by
  induction u with
  | nil => exact .nil _
  | cons i u ih =>
    change i ≤ n+u.sum at e
    have q := h.2.1
    refine ⟨h.1,h.2.1,e,ih h.2.2.2 ?_⟩
    cases u with
    | nil => exact Nat.zero_le _
    | cons j u =>
      change 2*j ≤ i at q
      change j ≤ n+u.sum
      rw [List.sum_cons] at e; omega

theorem Valid.at_zero (h : Valid 0 u) : u = [] := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    have e := h.2.2.1
    rw [ih h.2.2.2,List.sum_nil] at e
    have := h.1; omega

def letter (n : ℕ) : List ℕ → Letter (K n)
  | [] => Letter.root n
  | i::u => (letter n u).sq i

@[simp] theorem weight (n : ℕ) (u : List ℕ) : (letter n u).wt = n+u.sum := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    change (letter n u).wt + i = _
    rw [ih,List.sum_cons]; omega

theorem Valid.word (h : Valid n u) : Word n (letter n u) := by
  induction u with
  | nil => exact .start
  | cons i u ih =>
    exact (ih h.2.2.2).step _ (by rw [weight]; exact h.2.2.1)

theorem Valid.raise (h : Valid n u) :
    ∃ c : Trans n, c.low = letter n u ∧ c.top = letter (n+1) u := by
  induction u with
  | nil => exact ⟨Trans.fundamental n,rfl,rfl⟩
  | cons i u ih =>
    obtain ⟨c,hc,gc⟩ := ih h.2.2.2
    have e : i ≤ c.low.wt := by rw [hc,weight]; exact h.2.2.1
    exact ⟨c.sq i e,congrArg (fun a : Letter (K n) => a.sq i) hc,
      congrArg (fun a : Letter (K (n+1)) => a.sq i) gc⟩

def twice (n : ℕ) (u : List ℕ) := (n+u.sum)::u

theorem Valid.twice (h : Valid n u) (g : 0 < n) : Valid n (Index.twice n u) := by
  refine ⟨by omega,?_,le_rfl,h⟩
  cases u with
  | nil => exact Nat.zero_le _
  | cons i u =>
    have e := h.2.2.1
    change 2*i ≤ _
    rw [List.sum_cons]; omega

theorem letter_twice (n : ℕ) (u : List ℕ) :
    letter n (twice n u) = (letter n u).twice := by
  rw [Letter.twice_eq,weight]; rfl

theorem reduce (h : Valid (n+1) u) :
    Valid n u ∨ ∃ v, Valid (n+1) v ∧ u = twice (n+1) v := by
  by_cases e : first u ≤ n+u.tail.sum
  · exact Or.inl (h.lower e)
  right
  have t := h.head
  cases u with
  | nil => exact False.elim (e (Nat.zero_le _))
  | cons i u =>
    change ¬i ≤ n+u.sum at e
    change i ≤ n+1+u.sum at t
    exact ⟨u,h.2.2.2,by rw [show i=n+1+u.sum by omega]; rfl⟩

end Index

end Barratt.Sym

end

/-! Follow the indices in the transgression and binary-power
construction of the basis. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Index
variable {n m k i j d : ℕ} {u v w : List ℕ}

abbrev ListOf := List (List ℕ)
variable {l r : ListOf}

def block (n : ℕ) : List ℕ → ℕ → ListOf → ListOf
  | _, 0, l => l
  | a, i+1, l => block n (twice n a) i (a::l)

def inflate (n k : ℕ) : ListOf → ListOf → ListOf
  | [], b => b
  | a::r, b => inflate n k r (block n a k b)

theorem block_map (n : ℕ) (u : List ℕ) (k : ℕ) (l : ListOf) :
    (block n u k l).map (letter n) = (letter n u).powers k (l.map (letter n)) := by
  induction k generalizing u l with
  | zero => rfl
  | succ k ih => rw [block,ih,letter_twice,Letter.powers,List.map_cons]

theorem inflate_map (n k : ℕ) {c : List (Trans n)}
    (h : c.map Trans.top = r.map (letter (n+1))) (l : ListOf) :
    (inflate (n+1) k r l).map (letter (n+1)) =
      Trans.extend k c (l.map (letter (n+1))) := by
  induction r generalizing c l with
  | nil =>
    have e : c = [] := List.map_eq_nil_iff.mp h
    subst c; rfl
  | cons a r ih =>
    cases c with
    | nil => simp at h
    | cons b c =>
      simp only [List.map_cons,List.cons.injEq] at h
      rw [inflate,ih h.2,block_map,Trans.extend,h.1]

def Admitted (n : ℕ) (l : ListOf) := ∀ u ∈ l, Valid n u

theorem Admitted.collect (h : Admitted n l) : ∃ c : List (Trans n),
    c.map Trans.low = l.map (letter n) ∧ c.map Trans.top = l.map (letter (n+1)) := by
  induction l with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons a l ih =>
    obtain ⟨b,hb,gb⟩ := (h a (List.mem_cons_self ..)).raise
    obtain ⟨r,er,fr⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    exact ⟨b::r,by simp [hb,er],by simp [gb,fr]⟩

theorem Admitted.block (h : Admitted n l) (g : Valid n u) (p : 0 < n) (k : ℕ) :
    Admitted n (Index.block n u k l) := by
  induction k generalizing l u with
  | zero => exact h
  | succ k ih =>
    exact ih (fun v hv => (List.mem_cons.mp hv).elim (fun e => e.symm ▸ g) (h v)) (g.twice p)

theorem Admitted.inflate (h : Admitted (n+1) l) (g : Admitted n r) (k : ℕ) :
    Admitted (n+1) (Index.inflate (n+1) k r l) := by
  induction r generalizing l with
  | nil => exact h
  | cons a r ih =>
    exact ih (h.block ((g a (List.mem_cons_self ..)).mono (Nat.le_succ n)) (by omega) k)
      (fun z hz => g z (List.mem_cons_of_mem _ hz))

theorem mem_block (h : u ∈ l) (n k : ℕ) (v : List ℕ) : u ∈ block n v k l := by
  induction k generalizing l v with
  | zero => exact h
  | succ k ih => exact ih (List.mem_cons_of_mem _ h) _

theorem mem_inflate (h : u ∈ l) (n k : ℕ) (r : ListOf) : u ∈ inflate n k r l := by
  induction r generalizing l with
  | nil => exact h
  | cons a r ih => exact ih (mem_block h _ _ _)

theorem from_block (h : u ∈ r) (g : v ∈ block n u k []) : v ∈ inflate n k r l := by
  have aux (b : ListOf) : v ∈ block n u k b := by
    suffices ∀ (i : ℕ) (x : List ℕ) (t : ListOf), block n x i (t ++ b) = block n x i t ++ b by
      simpa only [List.nil_append] using (show v ∈ block n u k ([] ++ b) by
        rw [this]; exact List.mem_append_left _ g)
    intro i
    induction i with
    | zero => intros; rfl
    | succ i ih => intro x t; rw [block,block,← List.cons_append,ih]
  induction r generalizing l with
  | nil => cases h
  | cons a r ih =>
    rcases List.mem_cons.mp h with rfl|e
    · exact mem_inflate (aux _) _ _ _
    · exact ih e

end Index

end Barratt.Sym

end

/-! All admissible words of bounded weight occur in the
finite basis. Reduction removes top squares one at a time. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Index
variable {n m k i j d : ℕ} {u v w : List ℕ}

theorem Valid.length (h : Valid n u) : u.length ≤ u.sum := by
  induction u with
  | nil => exact le_rfl
  | cons a u ih =>
    have t := ih h.2.2.2
    have r := h.1
    rw [List.sum_cons,List.length_cons]; omega

def power (n : ℕ) (u : List ℕ) : ℕ → List ℕ
  | 0 => u
  | j+1 => twice n (power n u j)

theorem power_next (n : ℕ) (u : List ℕ) (i : ℕ) :
    power n u (i+1) = power n (twice n u) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [power,ih]; rfl

theorem mem_power (n : ℕ) (h : i < k) (u : List ℕ) (l : ListOf) :
    power n u i ∈ block n u k l := by
  induction k generalizing i l u with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => exact mem_block (List.mem_cons_self ..) _ _ _
    | succ i => rw [power_next]; exact ih (by omega) _ _

theorem root_power {u : List ℕ} (h : Valid (n+1) u) : ∃ v i, Valid n v ∧ i ≤ u.length ∧
    v.sum ≤ u.sum ∧ u = power (n+1) v i := by
  rcases reduce h with g|⟨w,gw,rfl⟩
  · exact ⟨u,0,g,Nat.zero_le _,le_rfl,rfl⟩
  obtain ⟨v,i,hv,hi,hg,he⟩ := root_power gw
  refine ⟨v,i+1,hv,Nat.succ_le_succ hi,?_,by rw [power,← he]⟩
  rw [twice,List.sum_cons]; omega
termination_by u.length
decreasing_by subst_vars; simp [twice]

def book : ℕ → ℕ → ListOf
  | 0, _ => [[]]
  | n+1,k => inflate (n+1) k (book n k) []

theorem book_valid (n k : ℕ) : Admitted n (book n k) := by
  induction n with
  | zero =>
    intro u hu; simp only [book,List.mem_singleton] at hu
    subst u; exact .nil _
  | succ n ih => exact Admitted.inflate (by intro a e; cases e) ih _

theorem book_mem (h : Valid n u) (g : n+u.sum < k) : u ∈ book n k := by
  induction n generalizing u with
  | zero => rw [h.at_zero,book]; simp
  | succ n ih =>
    obtain ⟨v,i,hv,hi,hg,he⟩ := root_power h
    have t := h.length
    rw [book,he]
    exact from_block (ih hv (by omega)) (mem_power _ (by omega) _ _)

theorem book_basis (n k : ℕ) : ∀ i, i ≤ k → Letter.Basis ((book n k).map (letter n)) i := by
  induction n with
  | zero => exact fun _ _ => Zero.base
  | succ n ih =>
    obtain ⟨r,er,fr⟩ := (book_valid n k).collect
    rw [book,inflate_map n k fr]
    exact Trans.propagate r k (by rw [Trans.under,er]; exact ih)

end Index

end Barratt.Sym

end

/-! The coordinate of the unit and linear evaluation of a
tuple of coefficients. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U B E P : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {p : Cover E B} {f : Raw S B} {g : Raw T B} {r : Raw U B}

namespace Letter
variable {S : Obj} {l : List (Letter S)} {a : Letter S} {c : Coord l}

def empty : (l : List (Letter S)) → (shape l).idx
  | [] => ()
  | _::l => .inl (empty l)

def one (l : List (Letter S)) : Coord l := by
  classical
  exact fun j => if j = empty l then 1 else 0

@[simp] theorem eval_one (l : List (Letter S)) : eval l (one l) = constOp S 1 := by
  classical
  induction l with
  | nil => change constOp S _ = _; simp [one,empty]
  | cons a l ih =>
    have e : low (one (a::l)) = one l := by
      funext i; simp [low,one,empty]
      split <;> split <;> grind
    have g : high (one (a::l)) = 0 := by
      funext i; simp [high,one,empty]
    rw [eval_cons,e,g,eval_zero,zero_mult,add_zero,ih]

theorem mono_one (l : List (Letter S)) : Mono l 1 (one l) := by
  have hw (l : List (Letter S)) : (shape l).wt (empty l) = 0 := by
    induction l with
    | nil => rfl
    | cons a l ih => exact ih
  intro i hi
  exact if_neg (by rintro rfl; exact hi (by rw [hw]))

theorem one_empty (l : List (Letter S)) : one l (empty l) = 1 := if_pos rfl

theorem Mono.smul (h : Mono l n c) (x : F₂) : Mono l n (x • c) := by
  intro i hi; rw [Pi.smul_apply,h i hi,smul_zero]
theorem Mono.sum {ι : Type} (s : Finset ι) {c : ι → Coord l} (h : ∀ i ∈ s, Mono l n (c i)) :
    Mono l n (∑ i ∈ s, c i) := by
  intro j hj
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => h i hi _ hj

def linear (l : List (Letter S)) : Coord l →ₗ[F₂] Op S where
  toFun := eval l
  map_add' := eval_add l
  map_smul' t v := by
    change eval l _ = t • eval l v
    rcases binary t with rfl|rfl <;> simp

theorem free_cls (h : Free l (n+1)) (p : 0 < n) (g : Mono l (n+1) c) (e : cls (eval l c) = 0) :
    c = 0 := by
  obtain ⟨v,hv⟩ := zero_cls.mp e
  apply h g
  cases n with
  | zero => omega
  | succ n =>
    exact ⟨_,(piece_degree n v).grade rfl,by rw [diff_piece,hv,(g.closed.1.deg rfl).piece]⟩

end Letter

end Barratt.Sym

end
