import Barratt.Topology.Moore
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# A cubical model of the one-point compactification

For a nonempty finite set of coordinates, compactify the open cube by
collapsing exactly its boundary. Coordinate changes give an actual
homeomorphism to the one-point compactification of real coordinate space.
-/

noncomputable section
namespace Barratt.Frames
open Set
open scoped unitInterval OnePoint Classical

section OpenSet
variable {D : Type} [TopologicalSpace D] (U : Set D)

private def closeUp (x : D) : OnePoint U :=
  if h : x ∈ U then OnePoint.some ⟨x,h⟩ else ∞

omit [TopologicalSpace D] in
private theorem closeUp_preimage (s : Set (OnePoint U)) (hs : ∞ ∉ s) :
    closeUp U ⁻¹' s = Subtype.val '' (OnePoint.some ⁻¹' s) := by
  ext x
  constructor
  · intro hx
    change closeUp U x ∈ s at hx
    unfold closeUp at hx
    split at hx
    · rename_i h
      exact ⟨⟨x,h⟩,hx,rfl⟩
    · exact (hs hx).elim
  · rintro ⟨⟨y,hy⟩,h,rfl⟩
    change closeUp U y ∈ s
    rw [closeUp, dif_pos hy]
    exact h

private theorem closeUp_continuous [T2Space D] (hU : IsOpen U) : Continuous (closeUp U) := by
  apply continuous_def.mpr
  intro s hs
  by_cases h : ∞ ∈ s
  · apply isClosed_compl_iff.mp
    rw [← preimage_compl, closeUp_preimage U sᶜ (notMem_compl_iff.mpr h), preimage_compl]
    exact (((OnePoint.isOpen_def.mp hs).1 h).image continuous_subtype_val).isClosed
  · rw [closeUp_preimage U s h]
    exact hU.isOpenMap_subtype_val _ (OnePoint.isOpen_def.mp hs).2

end OpenSet

private def inside (N : Type) := (Cube.boundary N)ᶜ

private theorem inside_open (N : Type) [Fintype N] : IsOpen (inside N) := by
  have he : Cube.boundary N = ⋃ i : N, {y : N → I | y i = 0 ∨ y i = 1} := by
    ext y
    simp [Cube.boundary]
  unfold inside
  rw [he]
  exact (isClosed_iUnion_of_finite (fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const))).isOpen_compl

private def collapseBoundary (N : Type) :
    (CubeMap.sphere N).carrier → OnePoint (inside N) :=
  Quot.lift (closeUp (inside N)) (by
    intro x y h
    have hx : x ∉ inside N := fun hx => hx h.1
    have hy : y ∉ inside N := fun hy => hy h.2
    simp only [closeUp, dif_neg hx, dif_neg hy])

private theorem collapse_boundary (N : Type) (y : N → I) (hy : y ∈ Cube.boundary N) :
    collapseBoundary N (Quot.mk _ y) = ∞ := by
  change closeUp (inside N) y = ∞
  rw [closeUp, dif_neg (show y ∉ inside N from fun h => h hy)]

private theorem collapse_bijective (N : Type) [Nonempty N] :
    Function.Bijective (collapseBoundary N) := by
  constructor
  · intro x y
    refine Quot.inductionOn x (fun a => ?_)
    refine Quot.inductionOn y (fun b => ?_)
    change closeUp (inside N) a = closeUp (inside N) b → _
    unfold closeUp
    split <;> split
    · intro he
      exact congrArg (Quot.mk _) (congrArg Subtype.val (OnePoint.coe_injective he))
    · exact fun he => (OnePoint.coe_ne_infty _ he).elim
    · exact fun he => (OnePoint.infty_ne_coe _ he).elim
    · rename_i ha hb
      intro _
      exact Quot.sound ⟨not_not.mp ha, not_not.mp hb⟩
  · intro y
    cases y using OnePoint.rec with
    | infty =>
      let a : N → I := fun _ => 0
      exact ⟨Quot.mk _ a, collapse_boundary N a ⟨Classical.arbitrary N, Or.inl rfl⟩⟩
    | coe x =>
      refine ⟨Quot.mk _ x.val, ?_⟩
      change closeUp (inside N) x.val = OnePoint.some x
      rw [closeUp, dif_pos x.property]

private def compactCube (N : Type) [Fintype N] [Nonempty N] :
    (CubeMap.sphere N).carrier ≃ₜ OnePoint (inside N) := by
  letI : CompactSpace (CubeMap.sphere N).carrier :=
    Quot.compactSpace (r := fun x y => x ∈ Cube.boundary N ∧ y ∈ Cube.boundary N)
  letI := (inside_open N).locallyCompactSpace
  let e := Equiv.ofBijective (collapseBoundary N) (collapse_bijective N)
  exact Continuous.homeoOfEquivCompactToT2 (f := e)
    (continuous_quot_lift _ (closeUp_continuous _ (inside_open N)))

private def scale : Ioo (0 : ℝ) 1 ≃ₜ Ioo (-1 : ℝ) 1 where
  toFun x := ⟨2*x.val-1, by have := x.property; constructor <;> linarith [this.1, this.2]⟩
  invFun x := ⟨(x.val+1)/2, by have := x.property; constructor <;> linarith [this.1, this.2]⟩
  left_inv x := Subtype.ext (by dsimp; ring)
  right_inv x := Subtype.ext (by dsimp; ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def openCoordinates (N : Type) : inside N ≃ₜ (N → Ioo (0 : ℝ) 1) where
  toFun x i := ⟨(x.val i).val, by
    refine ⟨lt_of_le_of_ne (x.val i).property.1 ?_, lt_of_le_of_ne (x.val i).property.2 ?_⟩
    · exact fun h => x.property ⟨i, Or.inl (Subtype.ext h.symm)⟩
    · exact fun h => x.property ⟨i, Or.inr (Subtype.ext h)⟩⟩
  invFun y := ⟨fun i => ⟨(y i).val, (y i).property.1.le, (y i).property.2.le⟩, by
    rintro ⟨i, h | h⟩
    · exact (y i).property.1.ne' (congrArg Subtype.val h)
    · exact (y i).property.2.ne (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply continuous_pi
    intro i
    exact (continuous_subtype_val.comp
      ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := by fun_prop

private def toReal (N : Type) : inside N ≃ₜ (N → ℝ) :=
  (openCoordinates N).trans <| Homeomorph.piCongrRight
    (fun _ => scale.trans (orderIsoIooNegOneOne ℝ).symm.toHomeomorph)

def cubeHomeo (N : Type) [Fintype N] [Nonempty N] :
    (CubeMap.sphere N).carrier ≃ₜ OnePoint (N → ℝ) :=
  (compactCube N).trans (toReal N).onePointCongr

theorem cube_boundary {N : Type} [Fintype N] [Nonempty N]
    (y : N → I) (hy : y ∈ Cube.boundary N) :
    cubeHomeo N (Quot.mk _ y) = ∞ := by
  change (toReal N).onePointCongr (collapseBoundary N (Quot.mk _ y)) = ∞
  rw [collapse_boundary N y hy]
  rfl

end Barratt.Frames

end

/-!
# Based parameterizations of the quaternionic spheres

Both parameterizations factor through homeomorphisms out of the cubical
sphere. Linear changes of coordinates are chosen noncanonically, without
an orientation convention. The seven-dimensional sphere uses the product
norm on the pair of quaternions. A radial map accounts for the change
from the Euclidean norm used by stereographic projection.
-/

noncomputable section
namespace Barratt.Frames
open Metric Module NormedSpace Submodule
open scoped unitInterval OnePoint Quaternion

private def quatCoordinates : (Fin 4 → ℝ) ≃L[ℝ] ℍ :=
  (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (by simp [Quaternion.finrank_eq_four])).some

def fourHomeo : (CubeMap.sphere (Fin 4)).carrier ≃ₜ OnePoint ℍ :=
  (cubeHomeo (Fin 4)).trans quatCoordinates.toHomeomorph.onePointCongr

def four : C((Fin 4 → I), OnePoint ℍ) :=
  ⟨fun y => fourHomeo (Quot.mk _ y), fourHomeo.continuous.comp continuous_quot_mk⟩

theorem four_boundary (y : Fin 4 → I) (hy : y ∈ Cube.boundary (Fin 4)) : four y = ∞ := by
  change quatCoordinates.toHomeomorph.onePointCongr (cubeHomeo (Fin 4) (Quot.mk _ y)) = ∞
  rw [cube_boundary y hy]
  rfl

section Radial
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem image_ne_zero (L : E ≃L[ℝ] F) (x : sphere (0 : E) 1) :
    L x.val ≠ 0 :=
  fun h => ne_zero_of_mem_unit_sphere x (L.injective (h.trans L.map_zero.symm))

private def radial (L : E ≃L[ℝ] F) (x : sphere (0 : E) 1) : sphere (0 : F) 1 :=
  ⟨normalize (L x.val), by
    rw [mem_sphere, dist_zero_right]
    exact norm_normalize (image_ne_zero L x)⟩

private theorem radial_continuous (L : E ≃L[ℝ] F) : Continuous (radial L) := by
  have hc : Continuous (fun x : sphere (0 : E) 1 => L x.val) :=
    L.continuous.comp continuous_subtype_val
  exact ((hc.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (image_ne_zero L x))).smul hc).subtype_mk _

private theorem radial_left (L : E ≃L[ℝ] F) (x : sphere (0 : E) 1) :
    radial L.symm (radial L x) = x := by
  apply Subtype.ext
  change normalize (L.symm (‖L x.val‖⁻¹ • L x.val)) = x.val
  rw [map_smul, L.symm_apply_apply, normalize_smul_of_pos
    (inv_pos.mpr (norm_pos_iff.mpr (image_ne_zero L x)))]
  exact normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere x)

private def radialHomeo (L : E ≃L[ℝ] F) : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1 where
  toFun := radial L
  invFun := radial L.symm
  left_inv := radial_left L
  right_inv := radial_left L.symm
  continuous_toFun := radial_continuous L
  continuous_invFun := radial_continuous L.symm

end Radial

private abbrev E8 := EuclideanSpace ℝ (Fin 8)

private def coord8 : (ℍ × ℍ) ≃L[ℝ] E8 :=
  (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (by simp [E8, Module.finrank_prod, Quaternion.finrank_eq_four])).some

private def pole : sphere (0 : ℍ × ℍ) 1 :=
  ⟨(1,0), by simp [Prod.norm_def]⟩

private def north := radialHomeo coord8 pole

private def coord7 : (Fin 7 → ℝ) ≃L[ℝ] (ℝ ∙ north.val)ᗮ := by
  letI : Fact (finrank ℝ E8 = 7+1) := ⟨by simp [E8]⟩
  refine (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq ?_).some
  rw [finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 7) (ne_zero_of_mem_unit_sphere north)]
  simp

private def stereo : OnePoint (Fin 7 → ℝ) ≃ₜ sphere (0 : E8) 1 :=
  coord7.toHomeomorph.onePointCongr.trans
    (onePointHyperplaneHomeoUnitSphere (norm_eq_of_mem_sphere north))

private theorem stereo_infty : stereo ∞ = north := rfl

def sevenHomeo : (CubeMap.sphere (Fin 7)).carrier ≃ₜ sphere (0 : ℍ × ℍ) 1 :=
  ((cubeHomeo (Fin 7)).trans stereo).trans (radialHomeo coord8).symm

def seven : C((Fin 7 → I), ↥(sphere (0 : ℍ × ℍ) 1)) :=
  ⟨fun y => sevenHomeo (Quot.mk _ y), sevenHomeo.continuous.comp continuous_quot_mk⟩

theorem seven_boundary (y : Fin 7 → I) (hy : y ∈ Cube.boundary (Fin 7)) :
    (seven y).val = (1,0) := by
  change ((radialHomeo coord8).symm (stereo (cubeHomeo (Fin 7) (Quot.mk _ y)))).val = _
  rw [cube_boundary y hy, stereo_infty, north, Homeomorph.symm_apply_apply]
  rfl

theorem four_surjective : Function.Surjective four :=
  fourHomeo.surjective.comp (fun z => Quot.exists_rep z)

theorem seven_surjective : Function.Surjective seven :=
  sevenHomeo.surjective.comp (fun z => Quot.exists_rep z)

private theorem collapse_eq_iff {N : Type} (x y : N → I) :
    (Quot.mk (fun u v => u ∈ Cube.boundary N ∧ v ∈ Cube.boundary N) x = Quot.mk _ y) ↔
      x = y ∨ x ∈ Cube.boundary N ∧ y ∈ Cube.boundary N := by
  constructor
  · intro h
    rw [Quot.eq] at h
    induction h with
    | rel _ _ h => exact Or.inr h
    | refl => exact Or.inl rfl
    | symm _ _ _ ih => exact ih.imp Eq.symm And.symm
    | trans _ _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | ⟨hx,hy⟩
      · exact ih₂
      rcases ih₂ with rfl | ⟨_,hz⟩
      · exact Or.inr ⟨hx,hy⟩
      exact Or.inr ⟨hx,hz⟩
  · rintro (rfl | h)
    · rfl
    · exact Quot.sound h

theorem four_eq_iff (x y : Fin 4 → I) :
    four x = four y ↔
      x = y ∨ x ∈ Cube.boundary (Fin 4) ∧ y ∈ Cube.boundary (Fin 4) :=
  fourHomeo.injective.eq_iff.trans (collapse_eq_iff x y)

theorem seven_eq_iff (x y : Fin 7 → I) :
    seven x = seven y ↔
      x = y ∨ x ∈ Cube.boundary (Fin 7) ∧ y ∈ Cube.boundary (Fin 7) :=
  sevenHomeo.injective.eq_iff.trans (collapse_eq_iff x y)

end Barratt.Frames

end
