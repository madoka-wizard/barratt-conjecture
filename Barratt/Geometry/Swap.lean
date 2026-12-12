import Barratt.Space
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Interchanging two quaternionic coordinates

On the one-point compactification, keep the sum fixed and multiply the
difference on the left by a unit quaternion. The half-circle from 1 to
−1 gives a path from the identity to the transposition. Varying the
imaginary axis gives a homotopy, relative to both ends and infinity,
between the flipped path and the reversed path.
-/

noncomputable section
namespace Barratt.Swap

open scoped unitInterval OnePoint Quaternion
open Set

abbrev U := OnePoint (ℍ × ℍ)

/-! Joint continuity at infinity follows from compactness of the entire
parameter space. The complement of a neighborhood of infinity pulls
back to the image of a compact set under the family of inverses. -/

private theorem extend_continuous {K E : Type} [TopologicalSpace K] [TopologicalSpace E]
    [CompactSpace K] [T2Space K] [LocallyCompactSpace E] [T2Space E]
    (f g : K × E → E) (hf : Continuous f) (hg : Continuous g)
    (left : ∀ k x, g (k, f (k,x)) = x) (right : ∀ k x, f (k,g (k,x)) = x) :
    Continuous (fun z : K × OnePoint E => OnePoint.map (fun x => f (z.1,x)) z.2) := by
  let F (z : K × OnePoint E) := OnePoint.map (fun x => f (z.1,x)) z.2
  let G (p : K × E) := (p.1, OnePoint.some (g p))
  apply continuous_def.mpr
  intro s hs
  change IsOpen (F ⁻¹' s)
  by_cases h : ∞ ∈ s
  · rw [← isClosed_compl_iff]
    have ht : (F ⁻¹' s)ᶜ = G '' (univ ×ˢ (OnePoint.some ⁻¹' s)ᶜ) := by
      ext ⟨k,z⟩
      constructor
      · intro hz
        cases z with
        | infty => exact False.elim (hz h)
        | coe x =>
          refine ⟨(k,f (k,x)), ⟨mem_univ _, hz⟩, ?_⟩
          simp only [G, left]
      · rintro ⟨⟨k,x⟩, ⟨_,hx⟩, he⟩
        rw [← he]
        change f (k, g (k,x)) ∉ (OnePoint.some ⁻¹' s)
        rwa [right]
    rw [ht]
    have hc : Continuous G := continuous_fst.prodMk (OnePoint.continuous_coe.comp hg)
    exact ((isCompact_univ.prod ((OnePoint.isOpen_def.mp hs).1 h)).image hc).isClosed
  · let e := Prod.map (id : K → K) (OnePoint.some : E → OnePoint E)
    have ht : F ⁻¹' s = e '' (f ⁻¹' (OnePoint.some ⁻¹' s)) := by
      ext ⟨k,z⟩
      constructor
      · intro hz
        cases z with
        | infty => exact False.elim (h hz)
        | coe x => exact ⟨(k,x), hz, rfl⟩
      · rintro ⟨⟨k,x⟩, hx, he⟩
        rw [← he]
        exact hx
    rw [ht]
    have hid : IsOpenMap (id : K → K) := fun s hs => by simpa using hs
    exact (hid.prodMap OnePoint.isOpenMap_coe) _ ((OnePoint.isOpen_def.mp hs).2.preimage hf)

def act (q : ℍ) (x : ℍ × ℍ) : ℍ × ℍ :=
  ((1/2 : ℝ) • (x.1 + x.2 + q * (x.1 - x.2)),
   (1/2 : ℝ) • (x.1 + x.2 - q * (x.1 - x.2)))

theorem act_one (x : ℍ × ℍ) : act 1 x = x := by
  apply Prod.ext <;> simp only [act, one_mul] <;> module

theorem act_neg (q : ℍ) (x : ℍ × ℍ) : act (-q) x = (act q x).swap := by
  simp [act, neg_mul, sub_eq_add_neg]

theorem act_swap (q : ℍ) (x : ℍ × ℍ) : act q x.swap = (act q x).swap := by
  rw [← act_neg]
  simp only [act, Prod.fst_swap, Prod.snd_swap, add_comm x.2 x.1,
             ← neg_sub x.1 x.2, mul_neg, neg_mul]

theorem act_mul (q p : ℍ) (x : ℍ × ℍ) : act q (act p x) = act (q*p) x := by
  have h₁ : (act p x).1 + (act p x).2 = x.1 + x.2 := by unfold act; module
  have h₂ : (act p x).1 - (act p x).2 = p * (x.1 - x.2) := by unfold act; module
  rw [act, h₁, h₂, ← mul_assoc]
  rfl

def action (q : ℍ) : U → U := OnePoint.map (act q)

theorem continuous_action {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (q : K → ℍ) (hc : Continuous q) (hn : ∀ t, Quaternion.normSq (q t) = 1) :
    Continuous (fun p : K × U => action (q p.1) p.2) := by
  apply extend_continuous (fun p => act (q p.1) p.2) (fun p => act (star (q p.1)) p.2)
  · unfold act
    fun_prop
  · unfold act
    fun_prop
  · intro k x
    simp only [act_mul, Quaternion.star_mul_self, hn, Quaternion.coe_one, act_one]
  · intro k x
    simp only [act_mul, Quaternion.self_mul_star, hn, Quaternion.coe_one, act_one]

def flip : C(U,U) := ⟨_, (Homeomorph.prodComm ℍ ℍ).onePointCongr.continuous⟩

theorem flip_coe (x : ℍ × ℍ) : flip ↑x = ↑x.swap := rfl
theorem flip_base : flip ∞ = ∞ := rfl
theorem flip_flip (z : U) : flip (flip z) = z := by cases z <;> rfl

theorem action_one (z : U) : action 1 z = z := by
  cases z using OnePoint.rec with
  | infty => rfl
  | coe x => exact congrArg OnePoint.some (act_one x)

theorem action_neg (q : ℍ) (z : U) : action (-q) z = flip (action q z) := by
  cases z using OnePoint.rec with
  | infty => rfl
  | coe x => exact congrArg OnePoint.some (act_neg q x)

private def qi : ℍ := ⟨0,1,0,0⟩
private def qj : ℍ := ⟨0,0,1,0⟩

private def plane (a b c : ℝ) : ℍ := a • (1 : ℍ) + b • qi + c • qj

private theorem plane_norm (a b c : ℝ) :
    Quaternion.normSq (plane a b c) = a^2 + b^2 + c^2 := by
  simp [Quaternion.normSq_def', plane, qi, qj, Quaternion.re_smul]

private def cs (t : I) := Real.cos (Real.pi * t)
private def sn (t : I) := Real.sin (Real.pi * t)

private theorem circle (t : I) : cs t ^ 2 + sn t ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq _

def phase (t : I) := plane (cs t) (sn t) 0

theorem norm_phase (t : I) : Quaternion.normSq (phase t) = 1 := by
  simp [phase, plane_norm, circle]

theorem continuous_phase : Continuous phase := by
  unfold phase plane cs sn
  fun_prop

def rot : C(I × U, U) :=
  ⟨_, continuous_action phase continuous_phase norm_phase⟩

theorem rot_zero (z : U) : rot (0,z) = z := by
  change action (phase 0) z = z
  rw [show phase 0 = 1 by simp [phase, cs, sn, plane], action_one]

theorem rot_one (z : U) : rot (1,z) = flip z := by
  change action (phase 1) z = flip z
  rw [show phase 1 = -1 by simp [phase, cs, sn, plane], action_neg, action_one]

theorem rot_base (t : I) : rot (t,∞) = ∞ := rfl

theorem flip_rot (t : I) (z : U) : flip (rot (t,z)) = rot (t,flip z) := by
  cases z using OnePoint.rec with
  | infty => rfl
  | coe x => exact congrArg OnePoint.some (act_swap (phase t) x).symm

/-- Rotate the imaginary axis along the arc from −i through j to i. -/
def phase₂ (st : I × I) : ℍ :=
  plane (-cs st.2) (-(cs st.1 * sn st.2)) (sn st.1 * sn st.2)

theorem norm_phase₂ (st : I × I) : Quaternion.normSq (phase₂ st) = 1 := by
  unfold phase₂
  rw [plane_norm, neg_sq, neg_sq, mul_pow, mul_pow, add_assoc,
      ← add_mul, circle, one_mul, circle]

theorem continuous_phase₂ : Continuous phase₂ := by
  unfold phase₂ plane cs sn
  fun_prop

def deform : C((I × I) × U, U) :=
  ⟨_, continuous_action phase₂ continuous_phase₂ norm_phase₂⟩

theorem deform_start (t : I) (z : U) : deform ((0,t),z) = flip (rot (t,z)) := by
  have h : phase₂ (0,t) = -phase t := by
    simp [phase₂, phase, cs, sn, plane, add_comm]
  change action (phase₂ (0,t)) z = flip (action (phase t) z)
  rw [h, action_neg]

theorem deform_finish (t : I) (z : U) :
    deform ((1,t),z) = rot (unitInterval.symm t,z) := by
  have h : phase₂ (1,t) = phase (unitInterval.symm t) := by
    simp [phase₂, phase, cs, sn, unitInterval.coe_symm_eq, mul_sub,
          Real.cos_pi_sub, Real.sin_pi_sub]
  change action (phase₂ (1,t)) z = action (phase (unitInterval.symm t)) z
  rw [h]

theorem deform_zero (s : I) (z : U) : deform ((s,0),z) = flip z := by
  change action (phase₂ (s,0)) z = flip z
  rw [show phase₂ (s,0) = -1 by simp [phase₂, cs, sn, plane], action_neg, action_one]

theorem deform_one (s : I) (z : U) : deform ((s,1),z) = z := by
  change action (phase₂ (s,1)) z = z
  rw [show phase₂ (s,1) = 1 by simp [phase₂, cs, sn, plane], action_one]

theorem deform_base (s t : I) : deform ((s,t),∞) = ∞ := rfl

end Barratt.Swap
