import Barratt.Cohen.Order
import Barratt.Cohen.Pull

/-! Exact orders on the loop spaces of finite James stages. -/
noncomputable section
namespace Barratt.Cohen

namespace Shuffle
open Height LoopFam Reduced
open scoped unitInterval commutatorElement
attribute [local instance] Y_compact Y_t2 X_t2

open Second Cellular
def paths : LoopFam (loops J4).carrier J4 := ContinuousMap.id _

theorem upper_third (m : ℕ) (h : m ≤ 3) {U : Type} [TopologicalSpace U]
    (v : LoopFam U (stage Y m)) :
    cls (spin v (stageEval m) (stage_base m)) ^ 8 = 1 :=
  spin_power v (stageCollar Collar.mixed m) (stage_base m) (third m h)

theorem second_ne : cls (secondStage paths) ^ 8 ≠ 1 := by
  intro h
  obtain ⟨f,e⟩ := twice_lift
  have P : cls (secondStage (tilted f)) ^ 8 = 1 :=
    pull_power_any (tilted f) (secondStage paths) h
  rw [cls_of_homotopic e] at P
  exact Double.eight_nonzero P

theorem exact_orders :
    orderOf (cls (secondStage paths)) = 16 ∧ orderOf (cls (residual paths)) = 2 ∧
    orderOf (cls (simple paths)) = 4 := orders paths second_ne

theorem looped_min :
    IsLeast {m : ℕ | cls (spin (A := stage Y m)
      (ContinuousMap.id (loops (stage Y m)).carrier) (stageEval m) (stage_base m)) ^ 8 ≠ 1} 4 := by
  refine ⟨second_ne,fun m h => le_of_not_gt (fun hm => h ?_)⟩
  exact upper_third m (by omega) _

end Shuffle

end Barratt.Cohen
