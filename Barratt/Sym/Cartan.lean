import Barratt.AS.BinaryPull
import Barratt.Sym.Ordinary

/-! Cartan on all tuple objects, using the same natural primitive as for
the Alexander–Spanier product calculation. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

variable {u v : Op S}

def productFix (i : ℕ) (u v : Op S) :=
  record (S := S) (fun x =>
    Bin.fill (Bin.correct (Bin.comparison (eval v x)) i) (eval u x) (eval u x))

theorem eval_productFix (i : ℕ) (u v : Op S) (x : S.el X) :
    eval (productFix i u v) x =
    Bin.fill (Bin.correct (Bin.comparison (eval v x)) i) (eval u x) (eval u x) := by
  apply eval_record (a := fun y =>
    Bin.fill (Bin.correct (Bin.comparison (eval v y)) i) (eval u y) (eval u y))
  intro X Y f y
  dsimp only
  rw [eval_res,eval_res,(Bin.Compatible.correct (Bin.natural_comparison f _) i).fill]

theorem cartan (h : Cycle n u) (g : Cycle m v) (i : ℕ) :
    cls (square (n+m) i (mult 0 u v)) =
    ∑ j ∈ Finset.range (i+1), cls (mult 0 (square n j u) (square m (i-j) v)) := by
  rw [← map_sum]
  apply eq_cls.mpr
  by_cases e : i ≤ n+m
  · refine ⟨productFix (n+m-i) u v,op_ext ?_⟩
    intro X x
    rw [eval_diff,eval_productFix,eval_add,eval_square,eval_mult,higher_zero,Adem.eval_sum]
    simp only [eval_mult,higher_zero,eval_square]
    have t := (Bin.comparison_valid (g.dim.nil x) (S := Set.univ)
      (by rw [g.eval_closed]; exact fun _ _ => rfl)).diagonal
      (Bin.comparison_system _) (n+m-i) _ (h.dim.nil x)
      (by rw [h.eval_closed]; exact fun _ _ => rfl)
    rw [comparison_product (h.dim x) (g.dim x) i e,sub_two (AS.sq _ _ _) _] at t
    funext l
    exact (sub_eq_zero.mp (t l (fun _ _ => trivial))).symm
  · refine ⟨0,op_ext ?_⟩
    intro X x
    rw [diff_zero,eval_zero,eval_add,eval_square,sq_unstable (by omega),zero_add,Adem.eval_sum]
    simp only [eval_mult,higher_zero,eval_square]
    exact (productSum_large _ _ _ (by omega : n+m < i)).symm

theorem cartan_cross {v : Op T} (h : Cycle n u) (g : Cycle m v) (i : ℕ) :
    cls (square (n+m) i (cross u v)) =
    ∑ j ∈ Finset.range (i+1), cls (cross (square n j u) (square m (i-j) v)) := by
  simpa only [cross,rest_square] using
    cartan (h.rest (left S T)) (g.rest (right S T)) i

end Barratt.Sym
