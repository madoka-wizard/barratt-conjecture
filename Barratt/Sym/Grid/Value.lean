import Barratt.AS.Grid.Read
import Barratt.Sym.Sq

/-! Interchange of the two indices on the universal cocycle.
The primitive is a genuine operation on all labelled simplices. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U B E P : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {p : Cover E B} {f : Raw S B} {g : Raw T B} {r : Raw U B}

namespace Adem
open AS.Quad (coeff orient)
variable {u : Op S}

def outer (b : Bool) (r : ℕ) (u v : Op S) := if b then mult r v u else mult r u v
def band (b : Bool) (r j p : ℕ) (u : Op S) :=
  ∑ i ∈ Finset.range (p+j+1), (coeff i j * coeff (p+j-i) j) •
    outer b r (mult i u u) (mult (p+j-i) u u)
def grid (q p : ℕ) (u : Op S) :=
  ∑ j ∈ Finset.range (q+1), band (orient q) (q-j) j p u

theorem eval_sum {ι : Type} (s : Finset ι) (v : ι → Op S) (x : S.el X) :
    eval (∑ i ∈ s, v i) x = ∑ i ∈ s, eval (v i) x := by
  funext l; simp only [eval,Finset.sum_apply]

theorem eval_outer (b : Bool) (r : ℕ) (u v : Op S) (x : S.el X) :
    eval (outer b r u v) x = AS.Quad.outer b r (eval u x) (eval v x) := by
  cases b <;> simp only [outer,eval_mult,AS.Quad.outer,Bin.swap,Bool.false_eq_true,if_true,if_false]

theorem eval_grid (q p : ℕ) (u : Op S) (x : S.el X) :
    eval (grid q p u) x =
      AS.Quad.ademGrid q p (eval u x) (eval u x) (eval u x) (eval u x) := by
  simp only [grid,band,eval_sum,eval_smul,eval_outer,eval_mult,AS.Quad.ademGrid,
    AS.Quad.mainTerm,AS.Quad.band,AS.Quad.stripe,Finset.sum_apply,Nat.add_sub_cancel,
    AS.Quad.weight_diag,AS.Quad.block]

def filler (q p : ℕ) (u : Op S) :=
  record (S := S) (fun x =>
    AS.Quad.solution AS.Quad.comparison q p (eval u x) (eval u x) (eval u x) (eval u x))

theorem eval_filler (q p : ℕ) (u : Op S) (x : S.el X) :
    eval (filler q p u) x =
      AS.Quad.solution AS.Quad.comparison q p (eval u x) (eval u x) (eval u x) (eval u x) := by
  apply eval_record (a := fun y =>
    AS.Quad.solution AS.Quad.comparison q p (eval u y) (eval u y) (eval u y) (eval u y))
  intro X Y f y
  dsimp only
  rw [eval_res,AS.Quad.natural_solution f q p]

theorem interchange (h : Cycle n u) (q p : ℕ) : cls (grid q p u) = cls (grid p q u) := by
  apply eq_cls.mpr
  refine ⟨filler q p u,op_ext ?_⟩
  intro X x
  rw [eval_diff,eval_filler,eval_add,eval_grid,eval_grid]
  have e := AS.Quad.comparison_system.conclude AS.Quad.comparison_unit q p (h.dim.nil x)
    (S := Set.univ) (by rw [h.eval_closed]; exact fun _ _ => rfl)
  funext l
  exact (sub_eq_zero.mp (e l (fun _ _ => trivial))).symm
end Adem

end Barratt.Sym

end

/-! Diagonal terms of the grid on a universal cocycle. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U B E P : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {p : Cover E B} {f : Raw S B} {g : Raw T B} {r : Raw U B}

namespace Adem
open AS.Quad (coeff orient mirror_sum coeff_small)
variable {u v : Op S}

theorem reflected (h : diff u = 0) (g : diff v = 0) (r : ℕ) (x : F₂) :
    cls (x • mult r u v) + cls (x • mult r v u) = 0 := by
  rw [← map_add,← smul_add]
  have e : diff (mult (r+1) u v) = mult r u v + mult r v u := by
    rw [diff_mult_succ,h,g,zero_mult,mult_zero,add_zero,add_zero]
  rw [← e,map_smul,cls_diff,smul_zero]

theorem outer_cancel (b : Bool) (h : diff u = 0) (g : diff v = 0) (r : ℕ) (x : F₂) :
    cls (x • outer b r u v) + cls (x • outer b r v u) = 0 := by
  cases b
  · exact reflected h g r x
  · exact reflected g h r x

theorem mult_closed (h : Cycle n u) (k : ℕ) : diff (mult k u u) = 0 := by
  rw [diff_diagonal h.dim,h.closed,zero_mult,mult_zero,zero_add]

theorem band_value (h : Cycle n u) (b : Bool) (r j p : ℕ) :
    cls (band b r j p u) =
      if (p+j) % 2 = 0 then cls (coeff ((p+j)/2) j •
        mult r (mult ((p+j)/2) u u) (mult ((p+j)/2) u u)) else 0 := by
  rw [band,map_sum,mirror_sum]
  · split
    · rw [show p+j-(p+j)/2 = (p+j)/2 by omega]
      have he : ∀ c : F₂, c * c = c := by decide
      rw [he]; cases b <;> rfl
    · rfl
  · intro i hi
    rw [show p+j-(p+j-i) = i by omega,mul_comm (coeff (p+j-i) j)]
    exact outer_cancel b (mult_closed h _) (mult_closed h _) _ _

def mid (q p j : ℕ) (u : Op S) :=
  if (p+j) % 2 = 0 then cls (coeff ((p+j)/2) j •
    mult (q-j) (mult ((p+j)/2) u u) (mult ((p+j)/2) u u)) else 0

theorem grid_value (h : Cycle n u) (q p : ℕ) :
    cls (grid q p u) = ∑ j ∈ Finset.range (q+1), mid q p j u := by
  simp only [grid,map_sum,band_value h,mid]

theorem too_far (h : Degree n u) (e : n < k) : mult k u u = 0 := by
  apply op_ext
  intro X x
  rw [eval_mult,eval_zero,higher_too_far (h x) (h x) (.inl e)]

theorem mid_support {q p j : ℕ} (h : Degree n u) (he : mid q p j u ≠ 0) :
    (p+j)%2 = 0 ∧ j ≤ (p+j)/2 ∧ (p+j)/2 ≤ n ∧ q-j ≤ n+n-(p+j)/2 := by
  unfold mid at he
  split at he
  case isFalse => contradiction
  case isTrue h₀ =>
    refine ⟨h₀,?_,?_,?_⟩
    · by_contra! e
      rw [coeff_small e,zero_smul,map_zero] at he; contradiction
    · by_contra! e
      rw [too_far h e,mult_zero,smul_zero,map_zero] at he; contradiction
    · by_contra! e
      rw [too_far (h.mult h _) e,smul_zero,map_zero] at he; contradiction

end Adem

end Barratt.Sym

end
