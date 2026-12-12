import Barratt.Pairing.Self
import Barratt.Stable.Product

/-! The eighth multiple of the explicit class is nonzero.
The cone of a putative filling satisfies the hypotheses of the
secondary obstruction, in contradiction with its top product. -/
noncomputable section
namespace Barratt.Pairing
open AS Based Bands Hit Sphere
open scoped unitInterval
attribute [local instance] Y_compact Y_t2 X_compact X_t2 q_compact q_t2 top_compact top_t2
  Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2 Cone.moore_compact Cone.moore_t2 Cone.compact Cone.t2

variable {n m k : ℕ}

theorem count_low (g : Extension k) (p : 4 ≤ n) (e : n < 103)
    (h : Count V n m) : Count (Mapping g) n m := by
  obtain ⟨r,rfl⟩ : ∃ r, n = r+4 := ⟨n-4,by omega⟩
  obtain ⟨f,hf⟩ := h
  exact ⟨fun u => f (Red.pre (lowerMap g) u),fun u v h => low_injective g e u v (hf _ _ h)⟩

theorem top_one (g : Extension 3) : SqOneZero (Mapping g) 103 := by
  have H : SqOneZero (Hit.Moore 3) 101 :=
    Cone.moore_one dir (n := 100) (by decide) (by decide)
  have L := H.sus (by decide) (Cone.reducedCollar dir 3)
  exact L.cone (by decide) (alpha g.map)
    (sparse (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem cone_test (g : Extension 3) : Sym.Zone.Test (Mapping g) where
  finite := by
    intro n p e
    obtain ⟨r,rfl⟩ : ∃ r, n = r+1 := ⟨n-1,by omega⟩
    exact Sym.Zone.finite_part (count_low g (by omega) (by omega) (sizes _))
  gap := by
    intro n h x hx
    have H : Vanishes V.carrier F₂ n :=
      sparse (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact Sym.Zone.part_empty (count_low g (by omega) (by omega) (count_zero H)).vanishes hx
  top := by
    intro x hx
    obtain ⟨u,rfl⟩ := Sym.Zone.red_rep (n := 102) hx
    rw [Sym.Zone.power_val,Sym.Zone.val_zero]
    exact top_one g u

end Barratt.Pairing

namespace Barratt

theorem Actual.eight_nonzero : Actual.x ^ 8 ≠ 1 :=
  Pairing.exclude_square fun g u hu => (Pairing.cone_test g).product u hu

theorem exists_eight_ne_one :
    ∃ x : HomotopyGroup.Pi 102 X.carrier X.pt, pinchStar x = 1 ∧ x ^ 8 ≠ 1 :=
  ⟨Actual.x,Actual.projected,Actual.eight_nonzero⟩

theorem witness : WitnessGoal := ⟨Actual.x,Actual.eight_nonzero⟩

theorem exists_eight_ne_zero :
    ∃ x : Additive (HomotopyGroup.Pi 102 X.carrier X.pt), (8 : ℕ) • x ≠ 0 := by
  refine ⟨Additive.ofMul Actual.x,fun e => Actual.eight_nonzero ?_⟩
  exact congrArg Additive.toMul e

end Barratt
