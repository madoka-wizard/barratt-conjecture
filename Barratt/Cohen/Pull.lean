import Barratt.Loops.Family

/-! Precomposition of a power bound via mapping spaces. This also
works when the original parameter space is itself a loop space. -/
noncomputable section
namespace Barratt.Cohen

open LoopFam MulOpposite

variable {T V : Type} [TopologicalSpace T] [TopologicalSpace V] {D : Based}

theorem pull_power_any (u : C(V,T)) (f : LoopFam T D) {n : ℕ}
    (h : cls f ^ n = 1) : cls (f.comp u) ^ n = 1 := by
  let k : C(C(T,D.carrier),C(V,D.carrier)) :=
    ⟨fun g => g.comp u,ContinuousMap.continuous_precomp u⟩
  let P : FundamentalGroup _ (ContinuousMap.const T D.pt) →*
      FundamentalGroup _ (ContinuousMap.const V D.pt) := FundamentalGroup.map k (ContinuousMap.const T D.pt)
  have e : P (cls f).unop = (cls (f.comp u)).unop := rfl
  apply unop_injective
  rw [unop_pow,← e,← map_pow,← unop_pow,h,unop_one,map_one,unop_one]

theorem pull_class_any (u : C(V,T)) (f g : LoopFam T D) (h : cls f = cls g) :
    cls (f.comp u) = cls (g.comp u) := by
  let k : C(C(T,D.carrier),C(V,D.carrier)) :=
    ⟨fun a => a.comp u,ContinuousMap.continuous_precomp u⟩
  let P : FundamentalGroup _ (ContinuousMap.const T D.pt) →*
      FundamentalGroup _ (ContinuousMap.const V D.pt) := FundamentalGroup.map k (ContinuousMap.const T D.pt)
  apply unop_injective
  exact congrArg (fun x : G T D => P x.unop) h

end Barratt.Cohen
