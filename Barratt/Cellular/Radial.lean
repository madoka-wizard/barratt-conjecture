import Barratt.Cellular.Disk
import Barratt.Projective.HopfCone
import Barratt.Topology.Frames

/-! Polar coordinates for the upper 8-cell, with the Hopf attaching
sphere at radius one and the tip at the origin. -/
noncomputable section
namespace Barratt.Cellular

open scoped unitInterval Quaternion
open NormedSpace Metric HopfCone

namespace Radial
abbrev E := Fin 8 → ℝ
abbrev Disk8 := Disk (Fin 8)
def L : E ≃L[ℝ] (ℍ × ℍ) :=
  (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (by simp [E, Module.finrank_prod, Quaternion.finrank_eq_four])).some

theorem nz (q : S7) : L.symm q.val ≠ 0 :=
  fun h => ne_zero_of_mem_unit_sphere q (L.symm.injective (h.trans L.symm.map_zero.symm))

def ray : C(S7,E) := ⟨fun q => normalize (L.symm q.val),by
  have hc : Continuous (fun q : S7 => L.symm q.val) :=
    L.symm.continuous.comp continuous_subtype_val
  exact (hc.norm.inv₀ (fun q => norm_ne_zero_iff.mpr (nz q))).smul hc⟩

theorem unit (q : S7) : ‖ray q‖ = 1 := norm_normalize (nz q)

theorem inv (q : S7) : normalize (L (ray q)) = q.val := by
  change normalize (L (‖L.symm q.val‖⁻¹ • L.symm q.val)) = q.val
  rw [map_smul,L.apply_symm_apply,normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr (nz q)))]
  exact normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere q)

theorem injection : Function.Injective ray := by
  intro q w h
  apply Subtype.ext
  rw [← inv q,h,inv]

def u (v : E) (hv : v ≠ 0) : S7 := ⟨normalize (L v),by
  rw [mem_sphere,dist_zero_right]
  exact norm_normalize (fun h => hv (L.injective (h.trans L.map_zero.symm)))⟩

theorem direction (v : E) (hv : v ≠ 0) : ray (u v hv) = normalize v := by
  have h : L v ≠ 0 := fun h => hv (L.injective (h.trans L.map_zero.symm))
  change normalize (L.symm (‖L v‖⁻¹ • L v)) = _
  rw [map_smul,L.symm_apply_apply,normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr h))]

def polar : C(I × S7,Disk8) :=
  ⟨fun z => Disk.wrap ((1-(z.1:ℝ)) • ray z.2) (by
    rw [norm_smul,unit,mul_one,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr z.1.property.2)]
    linarith [z.1.property.1]),by
    apply Continuous.subtype_mk
    change Continuous fun z : I × S7 => (1-(z.1:ℝ)) • ray z.2
    fun_prop⟩

theorem radius (t : I) (q : S7) : ‖(polar (t,q)).val‖ = 1 - (t:ℝ) := by
  change ‖(1-(t:ℝ)) • ray q‖ = _
  rw [norm_smul,unit,mul_one,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr t.property.2)]

theorem of_tip (q : S7) : (polar (1,q)).val = 0 := by
  change (1-((1:I):ℝ)) • ray q = 0
  simp

theorem onto : Function.Surjective polar := by
  intro v
  by_cases h : v.val = 0
  · exact ⟨(1,base7),Subtype.ext ((of_tip _).trans h.symm)⟩
  let t : I := ⟨1-‖v.val‖,sub_nonneg.mpr (Disk.bound v),sub_le_self _ (norm_nonneg _)⟩
  refine ⟨(t,u v.val h),Subtype.ext ?_⟩
  change (1-(1-‖v.val‖)) • ray (u v.val h) = v.val
  rw [sub_sub_cancel,direction]
  exact norm_smul_normalize _

theorem equality (t s : I) (q w : S7) :
    polar (t,q) = polar (s,w) ↔ t = s ∧ (t = 1 ∨ q = w) := by
  constructor
  · intro h
    have e := congrArg (fun v : Disk8 => ‖v.val‖) h
    simp only [radius] at e
    have he : t = s := Subtype.ext (by linarith)
    subst s
    refine ⟨rfl,or_iff_not_imp_left.mpr ?_⟩
    intro ht
    have hn : 1 - (t:ℝ) ≠ 0 := sub_ne_zero.mpr fun k => ht (Subtype.ext k.symm)
    have H : (1-(t:ℝ)) • ray q = (1-(t:ℝ)) • ray w := congrArg Subtype.val h
    have G := congrArg (fun z : E => (1-(t:ℝ))⁻¹ • z) H
    rw [inv_smul_smul₀ hn,inv_smul_smul₀ hn] at G
    exact injection G
  · rintro ⟨rfl,rfl|rfl⟩
    · exact Subtype.ext ((of_tip q).trans (of_tip w).symm)
    · rfl

end Radial

end Barratt.Cellular
