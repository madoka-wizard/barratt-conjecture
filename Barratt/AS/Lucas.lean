import Barratt.AS.Quad.Product
import Mathlib.Data.Nat.Choose.Basic

section

/-! The two binomial coefficients retain the two orientations on
the second pair. Pascal's rule gives the interior boundary. -/
namespace Barratt.AS.Quad
variable {X : Type} {F G : Quad X}

def coeff (i j : ℕ) : F₂ := i.choose j

theorem pascal (i j : ℕ) : coeff (i+1) (j+1) = coeff i j + coeff i (j+1) := by
  rw [coeff,Nat.choose_succ_succ',Nat.cast_add]; rfl

theorem coeff_zero (i : ℕ) : coeff i 0 = 1 := by simp [coeff]

theorem coeff_small {i j : ℕ} (h : i < j) : coeff i j = 0 := by
  rw [coeff,Nat.choose_eq_zero_of_lt h,Nat.cast_zero]

def weight (j i k : ℕ) (F : Quad X) : Quad X :=
  (coeff (i+1) (j+1) * coeff k j) • F + (coeff i (j+1) * coeff k j) • flip₂ F

theorem Good.weight (h : Good F) (j i k : ℕ) : Good (Quad.weight j i k F) :=
  (h.smul _).add (h.flip₂.smul _)

theorem Same.weight (h : Same F G) (j i k : ℕ) :
    Same (Quad.weight j i k F) (Quad.weight j i k G) :=
  (h.smul _).add (h.flip₂.smul _)

theorem weight_add (F G : Quad X) (j i k : ℕ) :
    weight j i k (F+G) = weight j i k F + weight j i k G := by
  simp only [weight,flip₂_add,smul_add]; abel

theorem delta_weight (F : Quad X) (j i k : ℕ) :
    delta (weight j i k F) = weight j i k (delta F) := by
  rw [weight,delta_add,delta_smul,delta_smul,delta_flip₂]; rfl

theorem weight_zero (j i k : ℕ) : weight j i k (0 : Quad X) = 0 := by
  rw [weight,smul_zero,show flip₂ (0 : Quad X) = 0 from rfl,smul_zero,add_zero]

theorem weight_diag (j i k : ℕ) (F : Quad X) (u : Co X F₂) :
    weight j i k F u u u u = (coeff i j * coeff k j) • F u u u u := by
  simp only [weight,Pi.add_apply,Pi.smul_apply,flip₂]
  rw [← add_smul,← add_mul,pascal,add_assoc]
  have h (t : F₂) : t + t = 0 := by grind
  rw [h,add_zero]

theorem weight_small (j i k : ℕ) (h : i < j ∨ k < j) (F : Quad X) :
    weight j i k F = 0 := by
  unfold weight
  rcases h with h|h
  · rw [coeff_small (by omega : i+1 < j+1),coeff_small (by omega : i < j+1)]
    simp
  · rw [coeff_small h]; simp

set_option maxHeartbeats 1500000 in
theorem weight_faces (j i k : ℕ) (F : Quad X) :
    weight j (i+1) k (F + flip₁ F) + weight j i (k+1) (F + flip₂ F) =
      C (weight j i k F) + (if j = 0 then 0 else
        weight (j-1) i k F + row (weight (j-1) k i (row F))) := by
  funext a b c e l
  cases j with
  | zero =>
    rw [if_pos rfl,add_zero]
    simp only [weight,flip₁,flip₂,C,col,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,coeff_zero,pascal]
    grind
  | succ j =>
    simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one,weight,flip₁,flip₂,C,col,row,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,pascal]
    grind

end Barratt.AS.Quad

end

section

/-! Assembling the interior faces into a chain map on the two
indices of the Klein four resolution. -/
namespace Barratt.AS.Quad
variable {X : Type} {H : Bin X}

def stripe (H : Bin X) (j N : ℕ) : Quad X :=
  ∑ i ∈ Finset.range N, weight j i (N-1-i) (block H i (N-1-i))

def band (H : Bin X) (j p : ℕ) := stripe H j (p+j+1)

theorem band_good (h : Bin.Good H) (g : Bin.Local H) (j p : ℕ) : Good (band H j p) := by
  unfold band stripe
  apply Good.sum
  intro i
  exact (block_good h g _ _).weight _ _ _

theorem band_add (H K : Bin X) (j p : ℕ) : band (H+K) j p = band H j p + band K j p := by
  have he (i k) : block (H+K) i k = block H i k + block K i k := rfl
  simp only [band,stripe,he,weight_add,Finset.sum_add_distrib]

theorem band_eq {K : Bin X} (h : ∀ a b, a [] = 0 → b [] = 0 → H a b = K a b)
    (j p : ℕ) : band H j p = band K j p := by
  have he (i k : ℕ) : block H i k = block K i k := by
    funext a b c e; exact h _ _ (higher_nil _ _ _) (higher_nil _ _ _)
  simp only [band,stripe,he]

theorem stripe_small (H : Bin X) (j N : ℕ) (h : N ≤ 2*j) : stripe H j N = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  exact weight_small _ _ _ (by omega) _

theorem first_sum (H : Bin X) (j n : ℕ) :
    (∑ i ∈ Finset.range (n+1), weight j i (n-i) (firstFace H i (n-i))) =
    ∑ i ∈ Finset.range n, weight j (i+1) (n-1-i)
      (block H i (n-1-i) + flip₁ (block H i (n-1-i))) := by
  rw [Finset.sum_range_succ',show firstFace H 0 (n-0) = 0 by rw [firstFace,if_pos rfl],
    weight_zero,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [firstFace,if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel,show n-(i+1) = n-1-i by omega]

theorem last_sum (H : Bin X) (j n : ℕ) :
    (∑ i ∈ Finset.range (n+1), weight j i (n-i) (lastFace H i (n-i))) =
    ∑ i ∈ Finset.range n, weight j i (n-1-i+1)
      (block H i (n-1-i) + flip₂ (block H i (n-1-i))) := by
  rw [Finset.sum_range_succ,Nat.sub_self,show lastFace H n 0 = 0 by rw [lastFace,if_pos rfl],
    weight_zero,add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [show n-i = n-1-i+1 by omega,lastFace,if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel]

theorem turned_sum (H : Bin X) (j n : ℕ) :
    (∑ i ∈ Finset.range n,
      row (weight j (n-1-i) i (row (block H i (n-1-i))))) =
      row (stripe (Bin.swap H) j n) := by
  rw [stripe,row_sum]
  conv_rhs => rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [show n-1-(n-1-i) = i by omega]
  rfl

theorem border_sum (H : Bin X) (j n : ℕ) :
    (∑ i ∈ Finset.range (n+1), weight j i (n-i) (firstFace H i (n-i))) +
      (∑ i ∈ Finset.range (n+1), weight j i (n-i) (lastFace H i (n-i))) =
    C (stripe H j n) + (if j = 0 then 0 else
      stripe H (j-1) n + row (stripe (Bin.swap H) (j-1) n)) := by
  rw [first_sum,last_sum,← Finset.sum_add_distrib]
  simp only [weight_faces,Finset.sum_add_distrib]
  rw [← C_sum]
  by_cases he : j = 0
  · simp only [if_pos he,Finset.sum_const_zero]; rfl
  simp only [if_neg he,Finset.sum_add_distrib,turned_sum]; rfl

theorem stripe_delta (h : Bin.Good H) (j n : ℕ) :
    Same (delta (stripe H j (n+1))) (stripe (Bin.delta H) j (n+1) +
      (C (stripe H j n) + (if j = 0 then 0 else
        stripe H (j-1) n + row (stripe (Bin.swap H) (j-1) n)))) := by
  rw [← border_sum]
  unfold stripe
  simp only [delta_sum,Nat.add_sub_cancel,delta_weight,← Finset.sum_add_distrib,← weight_add]
  apply Same.sum
  intro i
  rw [← add_assoc]
  exact (block_delta h _ _).weight _ _ _

theorem band_delta (h : Bin.Good H) (j p : ℕ) :
    Same (delta (band H j p)) (band (Bin.delta H) j p +
      ((if p = 0 then 0 else C (band H j (p-1))) +
      (if j = 0 then 0 else band H (j-1) p + row (band (Bin.swap H) (j-1) p)))) := by
  have e : C (stripe H j (p+j)) = (if p = 0 then 0 else C (band H j (p-1))) := by
    split
    · rw [stripe_small _ _ _ (by omega),C_zero]
    · rw [band,show p-1+j+1 = p+j by omega]
  have k := stripe_delta h j (p+j)
  rw [e] at k
  cases j with
  | zero => simp only [band,if_true] at k ⊢; exact k
  | succ j =>
    simp only [band,Nat.succ_ne_zero,if_false,Nat.succ_sub_one] at k ⊢
    exact k

end Barratt.AS.Quad

end

section

/-! Pairing reflected terms in a finite sum; only the middle
term can remain. -/
namespace Barratt.AS.Quad

theorem mirror_sum {G : Type} [AddCommGroup G] (n : ℕ) (f : ℕ → G)
    (h : ∀ i, i ≤ n → f i + f (n-i) = 0) :
    (∑ i ∈ Finset.range (n+1), f i) = if n % 2 = 0 then f (n/2) else 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun i => 2*i = n)]
  have he : (∑ i ∈ Finset.range (n+1) with ¬ 2*i = n, f i) = 0 := by
    apply Finset.sum_involution (fun i _ => n-i)
    · intro i hi
      simp only [Finset.mem_filter,Finset.mem_range] at hi
      exact h i (by omega)
    · intro i hi _
      simp only [Finset.mem_filter,Finset.mem_range] at hi
      omega
    · intro i hi
      simp only [Finset.mem_filter,Finset.mem_range] at hi ⊢
      omega
    · intro i hi
      simp only [Finset.mem_filter,Finset.mem_range] at hi
      omega
  rw [he,add_zero]
  split
  · apply Finset.sum_eq_single_of_mem (n/2)
    · simp only [Finset.mem_filter,Finset.mem_range]; omega
    · intro i hi
      simp only [Finset.mem_filter,Finset.mem_range] at hi
      omega
  · apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_filter,Finset.mem_range] at hi
    omega

variable {X : Type} [TopologicalSpace X] {u v : Co X F₂}

theorem reflected_cancel (h : Closed u) (k : Closed v) (r : ℕ) (x : F₂) :
    value (x • higher r u v) + value (x • higher r v u) = 0 := by
  rcases bit x with rfl|rfl
  · rw [zero_smul,zero_smul,map_zero,zero_add]
  · rw [one_smul,one_smul,← map_add]
    exact zero_value.mpr (h.interchange k r)

end Barratt.AS.Quad

end

section

/-! Binary recursion for binomial coefficients in the prime
field. The first and the complementary diagonals will isolate an
ordinary Adem relation from its symmetric form. -/
namespace Barratt.AS.Quad
variable {n k i m : ℕ}

theorem bin_step (n k : ℕ) :
    coeff (n+2) (k+2) = coeff n k + coeff n (k+2) := by
  rw [pascal,pascal,pascal]; grind

theorem bin_step_one (n : ℕ) : coeff (n+2) 1 = coeff n 1 := by
  rw [pascal (n+1) 0,pascal n 0,coeff_zero,coeff_zero]; grind

theorem bin_even (n k : ℕ) : coeff (2*n) (2*k) = coeff n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => rw [coeff_small (by omega : 2*0 < 2*(k+1)),coeff_small (by omega : 0 < k+1)]
  | succ n ih =>
    cases k with
    | zero => rw [Nat.mul_zero,coeff_zero,coeff_zero]
    | succ k => rw [Nat.mul_succ,Nat.mul_succ,bin_step,ih,← Nat.mul_succ,ih,pascal]

theorem bin_even_odd (n k : ℕ) : coeff (2*n) (2*k+1) = 0 := by
  induction n generalizing k with
  | zero => exact coeff_small (by omega)
  | succ n ih =>
    rw [Nat.mul_succ]
    cases k with
    | zero => rw [Nat.mul_zero,bin_step_one]; exact ih 0
    | succ k =>
      rw [show 2*(k+1)+1=2*k+1+2 by omega,bin_step,ih,
        show 2*k+1+2=2*(k+1)+1 by omega,ih,zero_add]

theorem bin_odd (n k : ℕ) : coeff (2*n+1) (2*k) = coeff n k := by
  cases k with
  | zero => rw [Nat.mul_zero,coeff_zero,coeff_zero]
  | succ k =>
    rw [Nat.mul_succ,pascal,bin_even_odd,zero_add,show 2*k+1+1=2*(k+1) by omega,bin_even]

theorem bin_odd_odd (n k : ℕ) : coeff (2*n+1) (2*k+1) = coeff n k := by
  rw [pascal,bin_even,bin_even_odd,add_zero]

theorem bin_mod (n : ℕ) (h : k < 2^m) : coeff (n+2^m) k = coeff n k := by
  induction m generalizing n k with
  | zero =>
    rw [pow_zero] at h; rw [show k=0 by omega,coeff_zero,coeff_zero]
  | succ m ih =>
    rw [pow_succ] at h ⊢
    rcases (show ∃ r, n = 2*r ∨ n = 2*r+1 from ⟨n/2,by omega⟩) with ⟨r,rfl|rfl⟩ <;>
      rcases (show ∃ i, k = 2*i ∨ k = 2*i+1 from ⟨k/2,by omega⟩) with ⟨i,rfl|rfl⟩
    · rw [show 2*r+2^m*2=2*(r+2^m) by omega,bin_even,bin_even,ih r (by omega)]
    · rw [show 2*r+2^m*2=2*(r+2^m) by omega,bin_even_odd,bin_even_odd]
    · rw [show 2*r+1+2^m*2=2*(r+2^m)+1 by omega,bin_odd,bin_odd,ih r (by omega)]
    · rw [show 2*r+1+2^m*2=2*(r+2^m)+1 by omega,bin_odd_odd,bin_odd_odd,ih r (by omega)]

theorem bin_neg (p : 0 < k) (h : k < 2^m) : coeff (2^m-1-k) k = 0 := by
  induction m generalizing k with
  | zero => rw [pow_zero] at h; omega
  | succ m ih =>
    rw [pow_succ] at h ⊢
    rcases (show ∃ i, k = 2*i ∨ k = 2*i+1 from ⟨k/2,by omega⟩) with ⟨i,rfl|rfl⟩
    · rw [show 2^m*2-1-2*i=2*(2^m-1-i)+1 by omega,bin_odd,ih (by omega) (by omega)]
    · rw [show 2^m*2-1-(2*i+1)=2*(2^m-1-i) by omega,bin_even_odd]

end Barratt.AS.Quad

end
