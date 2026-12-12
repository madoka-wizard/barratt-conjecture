import Barratt.Cohen.Collect
import Barratt.Cellular.Four
import Barratt.DoubleLoop.Strong

/-! The fourth stage is the first on which the eighth power of
the loop evaluation fails. The original sphere detects it. -/
noncomputable section
namespace Barratt.Cohen

open Cellular Height Reduced LoopFam CubeMap

theorem three_power (B : Based) [T2Space B.sus.sus.carrier]
    [CompactSpace B.sus.carrier] [T2Space B.sus.carrier]
    (c : PointCollar B.sus) (h : idClass B.sus ^ 4 = 1) (m : ℕ) (hm : m ≤ 3) :
    cls ((eval c).comp (incl B.sus m).f) ^ 8 = 1 := by
  apply pull_power c
  let l := List.ofFn (id : Fin m → Fin m)
  have e : (incl B.sus m).f.comp (proj B.sus m) = indexed B.sus l := by
    apply ContinuousMap.ext
    intro x
    change word B.sus (List.ofFn x) = word B.sus ((List.ofFn id).map x)
    rw [List.map_ofFn,Function.comp_id]
  rw [ContinuousMap.comp_assoc,e,eval_indexed]
  exact three _ (by simpa using hm) (fun i => pre_power (axis B.sus i).get _
    (unitLoop_pow c h)) l

attribute [local instance] AS.cube_t2 AS.sphere_compact Y_compact Y_t2 X_t2

theorem third (m : ℕ) (hm : m ≤ 3) : cls (stageEval m) ^ 8 = 1 := by
  haveI : T2Space Z.sus.sus.carrier := X_t2
  haveI : CompactSpace Z.sus.carrier := Y_compact
  haveI : T2Space Z.sus.carrier := Y_t2
  exact three_power Z Collar.mixed Fold.four m hm

theorem fourth_ne : cls (stageEval 4) ^ 8 ≠ 1 :=
  stage_lower (Actual.construction.sphere Actual.filling) Actual.eight_nonzero

theorem fourth_order : orderOf (cls (stageEval 4)) = 16 :=
  orderOf_eq_prime_pow (p := 2) (n := 3) fourth_ne (stage_upper Fold.four 4 (by decide))

theorem earliest :
    IsLeast {m : ℕ | cls (stageEval m) ^ 8 ≠ 1} 4 := by
  refine ⟨fourth_ne,fun m h => ?_⟩
  exact le_of_not_gt (fun hm => h (third m (by omega)))

def original : LoopFam K X := Height.family (Actual.construction.sphere Actual.filling)

theorem through : ∃ f : C(K,St Y 4), cls original = cls ((stageEval 4).comp f) :=
  through_four original

theorem not_through : ¬ ∃ f : C(K,St Y 3), cls original = cls ((stageEval 3).comp f) := by
  rintro ⟨f,h⟩
  have H : cls original ^ 8 ≠ 1 :=
    Cellular.detects (Actual.construction.sphere Actual.filling) Actual.eight_nonzero
  rw [h] at H
  exact H (pre_power f _ (third 3 le_rfl))

theorem restricted_power (m : ℕ) (hm : m ≤ 3) :
    ((Double.powerMap X 8).comp (stageEval m)).Homotopic (unit _ X) := by
  apply homotopic_of_cls
  rw [Double.power_family,cls_unit]
  exact third m hm

theorem restricted_power_four :
    ¬ ((Double.powerMap X 8).comp (stageEval 4)).Homotopic (unit _ X) := by
  intro h
  have e := cls_of_homotopic h
  rw [Double.power_family,cls_unit] at e
  exact fourth_ne e

end Barratt.Cohen
