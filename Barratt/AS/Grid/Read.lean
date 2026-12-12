import Barratt.AS.Adem.Grid
import Barratt.AS.Quad.Pull
import Barratt.AS.Sq.Susp

section

/-! Swapping the two indices gives cohomologous diagonal operations. -/
namespace Barratt.AS.Quad
open Bin (unit)
variable {X : Type}

theorem band_constant (b : Bool) (r j p : ℕ) (h : 0 < r + (j+p)) :
    band (outer b r) j p (unit X) (unit X) (unit X) (unit X) = 0 := by
  simp only [band,stripe,Finset.sum_apply,Nat.add_sub_cancel]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [weight_diag,block]
  have hl : Len (0+1) (unit X) := vertex_len _
  by_cases e : 0 < i
  · rw [higher_too_far hl hl (.inl e),(outer_good _ _).left_zero,smul_zero]
  by_cases f : 0 < p+j-i
  · rw [higher_too_far hl hl (.inl f),(outer_good _ _).right_zero,smul_zero]
  rw [show i = 0 by omega,show p+j-0 = 0 by omega,higher_top hl]
  cases b <;> change (_ : F₂) • higher r (unit X) (unit X) = 0 <;>
    rw [higher_too_far hl hl (.inl (by omega)),smul_zero]

theorem grid_constant (q p : ℕ) (h : 0 < q+p) :
    ademGrid q p (unit X) (unit X) (unit X) (unit X) = 0 := by
  simp only [ademGrid,mainTerm,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_range] at hj
  exact band_constant _ _ _ _ (by omega)

def comparison (i j : ℕ) : Quad X := ademGrid i j + reflected ademGrid i j

theorem comparison_system : System (comparison (X := X)) := ademSystem.add ademSystem.reflected

theorem comparison_unit : VanUnit (comparison (X := X)) := by
  intro i j
  change ademGrid i j (unit X) (unit X) (unit X) (unit X) +
    ademGrid j i (unit X) (unit X) (unit X) (unit X) = 0
  by_cases h : i = j
  · rw [h,twice_zero]
  · rw [grid_constant _ _ (by omega),grid_constant _ _ (by omega),add_zero]

variable [TopologicalSpace X] [Nonempty X] {u : Co X F₂}

theorem interchange (hu : Closed u) (q p : ℕ) :
    value (ademGrid q p u u u u) = value (ademGrid p q u u u u) := by
  apply eq_value.mpr
  rw [sub_two]
  refine ⟨solution comparison q p u u u u,fun x => ?_⟩
  obtain ⟨S,hS,hs⟩ := hu x
  exact ⟨S,hS,comparison_system.conclude comparison_unit q p hu.nil hs⟩

end Barratt.AS.Quad

end

/-! Naturality of the equivariant grid and its comparison
primitive on all strings of vertices. -/
noncomputable section
namespace Barratt.AS.Quad
variable {X Y : Type} {f : X → Y}

theorem Compatible.smul {F : Quad X} {G : Quad Y} (h : Compatible f F G) (t : F₂) :
    Compatible f (t • F) (t • G) := by
  intro a b c e; simp only [Pi.smul_apply]
  exact congrArg (t • ·) (h a b c e)

theorem Compatible.weight {F : Quad X} {G : Quad Y} (h : Compatible f F G) (j i k : ℕ) :
    Compatible f (Quad.weight j i k F) (Quad.weight j i k G) :=
  (h.smul _).add ((show Compatible f (flip₂ F) (flip₂ G) from fun a b c e => h a b e c).smul _)

theorem Compatible.sum {F : ℕ → Quad X} {G : ℕ → Quad Y}
    (h : ∀ i, Compatible f (F i) (G i)) (n : ℕ) :
    Compatible f (∑ i ∈ Finset.range n, F i) (∑ i ∈ Finset.range n, G i) := by
  induction n with
  | zero => simpa only [Finset.range_zero,Finset.sum_empty] using Compatible.zero f
  | succ n ih => rw [Finset.sum_range_succ,Finset.sum_range_succ]; exact ih.add (h _)

theorem natural_grid (f : X → Y) (q p : ℕ) : Compatible f (ademGrid q p) (ademGrid q p) := by
  unfold ademGrid mainTerm
  apply Compatible.sum
  intro j
  unfold band stripe
  apply Compatible.sum
  intro i
  apply Compatible.weight
  intro a b c e
  cases orient q <;> simp only [block,outer,Bin.swap,Bool.false_eq_true,if_true,if_false,pull_higher]

theorem natural_comparison (f : X → Y) (q p : ℕ) :
    Compatible f (comparison q p) (comparison q p) :=
  (natural_grid f _ _).add (natural_grid f _ _).diag

theorem natural_solution (f : X → Y) (q p : ℕ) :
    Compatible f (solution comparison q p) (solution comparison q p) :=
  (Compatible.correct (natural_comparison f) _ _).fill

end Barratt.AS.Quad

end

section

/-! Extracting the diagonal terms after passage to cohomology.
The coefficient of a repeated index is just one binomial coefficient. -/
namespace Barratt.AS.Quad

variable {X : Type} [TopologicalSpace X] {u v : Co X F₂}

theorem outer_cancel (b : Bool) (h : Closed u) (k : Closed v) (r : ℕ) (x : F₂) :
    value (x • outer b r u v) + value (x • outer b r v u) = 0 := by
  cases b
  · exact reflected_cancel h k r x
  · exact reflected_cancel k h r x

variable [Nonempty X]

theorem band_value (h : Closed u) (b : Bool) (r j p : ℕ) :
    value (band (outer b r) j p u u u u) =
      if (p+j) % 2 = 0 then value (coeff ((p+j)/2) j •
        higher r (higher ((p+j)/2) u u) (higher ((p+j)/2) u u)) else 0 := by
  simp only [band,stripe,Finset.sum_apply,Nat.add_sub_cancel,weight_diag,block,map_sum]
  rw [mirror_sum (p+j)]
  · split
    · rw [show p+j-(p+j)/2 = (p+j)/2 by omega]
      have he : ∀ c : F₂, c * c = c := by decide
      rw [he]; cases b <;> rfl
    · rfl
  · intro i hi
    rw [show p+j-(p+j-i) = i by omega,mul_comm (coeff (p+j-i) j)]
    exact outer_cancel b (h.higher i) (h.higher _) _ _

def mid (q p j : ℕ) (u : Co X F₂) :=
  if (p+j) % 2 = 0 then value (coeff ((p+j)/2) j •
    higher (q-j) (higher ((p+j)/2) u u) (higher ((p+j)/2) u u)) else 0

theorem grid_value (h : Closed u) (q p : ℕ) :
    value (ademGrid q p u u u u) = ∑ j ∈ Finset.range (q+1), mid q p j u := by
  simp only [ademGrid,mainTerm,Finset.sum_apply,map_sum,band_value h,mid]

omit [Nonempty X] in
theorem mid_support {n q p j : ℕ} (h : Len (n+1) u) (he : mid q p j u ≠ 0) :
    (p+j)%2 = 0 ∧ j ≤ (p+j)/2 ∧ (p+j)/2 ≤ n ∧ q-j ≤ n+n-(p+j)/2 := by
  unfold mid at he
  split at he
  case isFalse => contradiction
  case isTrue h₀ =>
    refine ⟨h₀,?_,?_,?_⟩
    · by_contra! e
      rw [coeff_small e,zero_smul,map_zero] at he
      contradiction
    · by_contra! e
      rw [higher_too_far h h (.inl e),higher_right_zero,smul_zero,map_zero] at he
      contradiction
    · by_contra! e
      rw [higher_too_far (higher_len h h _) (higher_len h h _) (.inl e),smul_zero,map_zero] at he
      contradiction

end Barratt.AS.Quad

end
