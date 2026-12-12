import Barratt.AS.Quad.Fill

/-! Equivariant comparison for a square of inputs. The two
successive boundary contributions in each direction cancel. -/
namespace Barratt.AS.Quad
open Bin (unit)

abbrev Grid (X : Type) := ℕ → ℕ → Quad X
variable {X : Type} {A B : Grid X}

def bd (A : Grid X) (i j : ℕ) : Quad X :=
  (if i = 0 then 0 else R (A (i-1) j)) + (if j = 0 then 0 else C (A i (j-1)))

theorem bd_add (A B : Grid X) (i j : ℕ) :
    bd (fun p q => A p q + B p q) i j = bd A i j + bd B i j := by
  cases i <;> cases j <;> simp [bd,R_add,C_add]; abel

theorem bd_bd (A : Grid X) (i j : ℕ) : bd (bd A) i j = 0 := by
  cases i <;> cases j <;>
    simp [bd,apply_ite R,apply_ite C,R_zero,C_zero,R_add,C_add,R_self,C_self,R_C,twice]

theorem delta_bd (A : Grid X) (i j : ℕ) :
    delta (bd A i j) = bd (fun p q => delta (A p q)) i j := by
  cases i <;> cases j <;> simp [bd,delta_add,delta_zero,delta_R,delta_C]

theorem bd_same {i j : ℕ} (h : ∀ p q, p+q < i+j → Same (A p q) (B p q)) :
    Same (bd A i j) (bd B i j) := by
  unfold bd; apply Same.add
  · split
    · exact Same.refl _
    · exact (h _ _ (by omega)).R
  · split
    · exact Same.refl _
    · exact (h _ _ (by omega)).C

theorem bd_constant (A : Grid X) (i j : ℕ) (u : Co X F₂) :
    bd A i j u u u u = 0 := by
  cases i <;> cases j <;> simp [bd,R_diag,C_diag]

theorem bd_good {i j : ℕ} (h : ∀ p q, p+q < i+j → Good (A p q)) : Good (bd A i j) := by
  unfold bd; apply Good.add
  · split
    · exact Good.zero
    · exact (h _ _ (by omega)).R
  · split
    · exact Good.zero
    · exact (h _ _ (by omega)).C

structure System (A : Grid X) : Prop where
  good : ∀ i j, Good (A i j)
  chain : ∀ i j, Same (delta (A i j)) (bd A i j)

theorem System.add (h : System A) (g : System B) : System (fun i j => A i j + B i j) where
  good i j := (h.good i j).add (g.good i j)
  chain i j := by rw [delta_add,bd_add]; exact (h.chain i j).add (g.chain i j)

def reflected (A : Grid X) (i j : ℕ) := diag (A j i)

theorem System.reflected (h : System A) : System (Quad.reflected A) where
  good i j := (h.good j i).diag
  chain i j := by
    rw [Quad.reflected,delta_diag]
    have e : diag (bd A j i) = bd (Quad.reflected A) i j := by
      cases i <;> cases j <;> simp [bd,Quad.reflected,diag_add,diag_C,diag_R,add_comm]
      rfl
    rw [← e]
    exact (h.chain j i).diag

def correct (A : Grid X) (i j : ℕ) : Quad X :=
  A i j + ((if i = 0 then 0 else R (fill (correct A (i-1) j))) +
    (if j = 0 then 0 else C (fill (correct A i (j-1)))))
termination_by i+j

def solution (A : Grid X) (i j : ℕ) := fill (correct A i j)

theorem correct_eq (A : Grid X) (i j : ℕ) :
    correct A i j = A i j + bd (solution A) i j := by
  rw [correct]; rfl

theorem constant_correct (A : Grid X) (i j : ℕ) (u : Co X F₂) :
    correct A i j u u u u = A i j u u u u := by
  rw [correct_eq]; simp only [Pi.add_apply,bd_constant,add_zero]

theorem System.correct_good (h : System A) (i j : ℕ) : Good (correct A i j) := by
  rw [correct_eq]
  exact (h.good _ _).add (bd_good fun p q _ => (h.correct_good p q).fill)
termination_by i+j

def VanUnit (A : Grid X) := ∀ i j, A i j (unit X) (unit X) (unit X) (unit X) = 0

theorem System.solve (h : System A) (hv : VanUnit A) (i j : ℕ) :
    Same (delta (solution A i j)) (correct A i j) := by
  have he : Same (delta (correct A i j)) 0 := by
    rw [correct_eq,delta_add,delta_bd]
    have e : bd (correct A) i j = bd A i j := by
      have ha : correct A = fun p q => A p q + bd (solution A) p q :=
        funext fun _ => funext (correct_eq _ _)
      rw [ha,bd_add,bd_bd,add_zero]
    have b : Same (bd (fun p q => delta (solution A p q)) i j) (bd (correct A) i j) :=
      bd_same fun p q _ => h.solve hv p q
    rw [e] at b
    have k := (h.chain i j).add b
    rwa [twice] at k
  have hx := solves (h.correct_good i j) (by rw [constant_correct,hv i j]) he
  intro a b c e ha hb hc he
  have k := hx a b c e ha hb hc he
  change delta (solution A i j) a b c e + correct A i j a b c e = 0 at k
  exact (eq_neg_of_add_eq_zero_left k).trans (neg_two _)
termination_by i+j

theorem System.conclude (h : System A) (hv : VanUnit A) (i j : ℕ)
    {u : Co X F₂} (hu : u [] = 0) {S : Set X} (hc : Van S (d u)) :
    Van S (A i j u u u u - d (solution A i j u u u u)) := by
  have he := h.solve hv i j u u u u hu hu hu hu
  rw [constant_correct] at he
  have g : Good (solution A i j) := (h.correct_good i j).fill
  rw [← he,delta]
  intro l hl
  simp only [Pi.add_apply,Pi.sub_apply,g.loc (.inl hc) l hl,g.loc (.inr (.inl hc)) l hl,
    g.loc (.inr (.inr (.inl hc))) l hl,g.loc (.inr (.inr (.inr hc))) l hl,add_zero,sub_self]

end Barratt.AS.Quad
