import Barratt.AS.Grid.Read

/-! Adem relations in symmetric binomial form, with no restriction
on the degree of the input class. -/
noncomputable section
namespace Barratt.AS
namespace Quad

variable {X : Type} [TopologicalSpace X] {u : Co X F₂}

def factor (n p s : ℕ) : F₂ :=
  if n-s ≤ p then coeff (n-s) (p-(n-s)) else 0

def composed (n t s : ℕ) (u : Co X F₂) := sq (n+s) (t-s) (sq n s u)
def partTerm (n t p s : ℕ) (u : Co X F₂) :=
  value (factor n p s • composed n t s u)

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
      rw [sq_unstable e] at h
      unfold sq at h
      split at h
      · rw [higher_right_zero,smul_zero,map_zero] at h; contradiction
      · rw [smul_zero,map_zero] at h; contradiction
    · by_contra! e
      exact he (coeff_small (by omega))
    · by_contra! e
      rw [sq_unstable e,smul_zero,map_zero] at h; contradiction

def relation (n t p : ℕ) (u : Co X F₂) :=
  ∑ s ∈ Finset.range (t+1), partTerm n t p s u

theorem reindex {n t p q : ℕ} (h : Len (n+1) u) (e : p + q + t = 3*n) :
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
      unfold coeff; rw [Nat.choose_symm_of_eq_add (show n-s = p-(n-s) + (2*(n-s)-p) by omega)]
    rw [partTerm,factor,if_pos hs.2.2.1,hc,composed,sq,if_pos hs.2.2.2.2,sq,
      if_pos hs.2.1,mid,if_pos (by omega),show (p+(2*(n-s)-p))/2 = n-s by omega,
      show q-(2*(n-s)-p) = n+s-(t-s) by omega]

theorem symmetric_relation [Nonempty X] {n t p q : ℕ} (h : Len (n+1) u) (hc : Closed u)
    (e : p+q+t = 3*n) : relation n t p u = relation n t q u := by
  rw [← reindex h e,← reindex h (show q+p+t = 3*n by omega),
    ← grid_value hc,← grid_value hc]
  exact interchange hc q p

end Quad
end Barratt.AS

end

/-! A finite criterion for extracting a short list of compositions
from a pair of conjugate indices. The binomial coefficients are
evaluated by falling factorials. -/
noncomputable section
namespace Barratt.AS.Quad
variable {X : Type} [TopologicalSpace X] {u : Co X F₂}

def chooseFast (n k : ℕ) := n.descFactorial k / k.factorial

def fast (n p s : ℕ) : F₂ :=
  if n-s ≤ p then ↑(chooseFast (n-s) (p-(n-s))) else 0

theorem fast_eq (n p s : ℕ) : factor n p s = fast n p s := by
  simp only [factor,coeff,Nat.choose_eq_descFactorial_div_factorial,fast,chooseFast]

theorem relation_eq (n p t : ℕ) (u : Co X F₂) :
    relation n t p u =
      ∑ i : Fin (t+1), value (fast n p i • composed n t i u) := by
  rw [relation,← Fin.sum_univ_eq_sum_range]
  simp only [partTerm,fast_eq]

theorem relation_filter [Nonempty X] {n t p q : ℕ} (u : Co X F₂) (h : Len (n+1) u)
    (hc : Closed u) (e : p + q + t = 3*n) (s : Finset (Fin (t+1)))
    (hs : ∀ i : Fin (t+1), fast n p i + fast n q i = if i ∈ s then 1 else 0) :
    (∑ i ∈ s, value (composed n t i u)) = 0 := by
  have he := symmetric_relation h hc e
  have hz : relation n t p u + relation n t q u = 0 := by
    rw [he,relation,← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [partTerm,← map_add,twice_zero,map_zero]
  rw [relation_eq,relation_eq,← Finset.sum_add_distrib] at hz
  have hv : ∀ i : Fin (t+1), value (fast n p i • composed n t i u) +
      value (fast n q i • composed n t i u) = if i ∈ s then value (composed n t i u) else 0 := by
    intro i
    rw [← map_add,← add_smul,hs]; split <;> simp
  simp only [hv,← Finset.sum_filter] at hz
  simpa using hz

set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
theorem check23 : ∀ i : Fin 6, fast 102 99 i + fast 102 202 i =
    if i ∈ ({0,1,3} : Finset (Fin 6)) then 1 else 0 := by decide +kernel

end Barratt.AS.Quad

end

/-! The three low Adem identities on classes of degree 102.
Together they force the Bockstein of the fourth square to vanish. -/
noncomputable section
namespace Barratt.AS
open Quad

set_option maxRecDepth 10000 in
theorem check12 : ∀ i : Fin 4, fast 102 100 i + fast 102 203 i =
    if i ∈ ({2,3} : Finset (Fin 4)) then 1 else 0 := by decide +kernel

set_option maxRecDepth 10000 in
theorem check14 : ∀ i : Fin 6, fast 102 98 i + fast 102 203 i =
    if i ∈ ({4,5} : Finset (Fin 6)) then 1 else 0 := by decide +kernel

variable {X : Type} [TopologicalSpace X] [Nonempty X] {u : Co X F₂}

omit [Nonempty X] in
theorem cancel_value {v : Co X F₂} (h : value u + value v = 0) : value u = value v :=
  (eq_neg_of_add_eq_zero_left h).trans (by rw [← map_neg,neg_two])

theorem adem_one_two (h : Len (102+1) u) (hc : Closed u) :
    value (sq 104 1 (sq 102 2 u)) = value (sq 102 3 u) := by
  have he := relation_filter (n := 102) (t := 3) (p := 100) (q := 203) u h hc rfl _ check12
  rw [Finset.sum_insert (by decide),Finset.sum_singleton] at he
  change value (sq 104 1 (sq 102 2 u)) + value (sq 105 0 (sq 102 3 u)) = 0 at he
  rw [sq_zero (sq_len h 3)] at he
  exact cancel_value he

theorem adem_one_four (h : Len (102+1) u) (hc : Closed u) :
    value (sq 106 1 (sq 102 4 u)) = value (sq 102 5 u) := by
  have he := relation_filter (n := 102) (t := 5) (p := 98) (q := 203) u h hc rfl _ check14
  rw [Finset.sum_insert (by decide),Finset.sum_singleton] at he
  change value (sq 106 1 (sq 102 4 u)) + value (sq 107 0 (sq 102 5 u)) = 0 at he
  rw [sq_zero (sq_len h 5)] at he
  exact cancel_value he

theorem adem_two_three (h : Len (102+1) u) (hc : Closed u) :
    value (sq 102 5 u) + value (sq 103 4 (sq 102 1 u)) + value (sq 105 2 (sq 102 3 u)) = 0 := by
  have he := relation_filter (n := 102) (t := 5) (p := 99) (q := 202) u h hc rfl _ check23
  rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton,
    ← add_assoc] at he
  change value (sq 102 5 (sq 102 0 u)) + value (sq 103 4 (sq 102 1 u)) +
    value (sq 105 2 (sq 102 3 u)) = 0 at he
  rwa [sq_zero h] at he

theorem sq_one_four_zero {x : X} (h : Len (102+1) u) (hc : Closed u) (hb : Germ x u)
    (h₁ : Exact (sq 102 1 u)) (h₂ : Exact (sq 102 2 u)) : Exact (sq 106 1 (sq 102 4 u)) := by
  have h₃ : Exact (sq 102 3 u) := by
    rw [← zero_value,← adem_one_two h hc]
    exact zero_value.mpr (h₂.sq (hb.sq _ _) _ _)
  have he := adem_two_three h hc
  rw [zero_value.mpr (h₁.sq (hb.sq _ _) _ _),zero_value.mpr (h₃.sq (hb.sq _ _) _ _),
    add_zero,add_zero] at he
  rw [← zero_value,adem_one_four h hc]; exact he

end Barratt.AS

end
