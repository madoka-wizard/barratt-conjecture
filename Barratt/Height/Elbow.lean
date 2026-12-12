import Barratt.Height.Eval
import Mathlib.Topology.Subpath

/-! One-dimensional estimates for a small perturbation followed
by a collapse to a band about the middle of the suspension. -/
noncomputable section
namespace Barratt.Height

open scoped unitInterval

def blend : C(I × I × I,I) :=
  ⟨fun z => clip ((1-z.1.val)*z.2.1.val + z.1.val*z.2.2.val),by fun_prop⟩

@[simp] theorem blend_left (x y : I) : blend (0,x,y) = x := by simp [blend,clip_val]
@[simp] theorem blend_right (x y : I) : blend (1,x,y) = y := by simp [blend,clip_val]
@[simp] theorem blend_same (s x : I) : blend (s,x,x) = x := by
  change clip ((1-s.val)*x.val + s.val*x.val) = x
  rw [show (1-s.val)*x.val + s.val*x.val = x.val by ring,clip_val]

def squeeze (η : ℝ) : C(I,I) :=
  ⟨fun t => clip (((t:ℝ)-1/2)/η + 1/2),by fun_prop⟩

variable {η : ℝ}

theorem squeeze_low (hη : 0 < η) {t : I} (h : (t:ℝ)-1/2 ≤ -η) :
    squeeze η t = 0 := by
  have he : ((t:ℝ)-1/2)/η ≤ -1 := (div_le_iff₀ hη).mpr (by linarith)
  exact clip_lo (by linarith)

theorem squeeze_high (hη : 0 < η) {t : I} (h : η ≤ (t:ℝ)-1/2) :
    squeeze η t = 1 := by
  have he : 1 ≤ ((t:ℝ)-1/2)/η := (le_div_iff₀ hη).mpr (by linarith)
  exact clip_hi (by linarith)

theorem squeeze_zero (hη : 0 < η) (h : η ≤ 1/8) : squeeze η 0 = 0 :=
  squeeze_low hη (by norm_num; linarith)

theorem squeeze_one (hη : 0 < η) (h : η ≤ 1/8) : squeeze η 1 = 1 :=
  squeeze_high hη (by norm_num; linarith)

def inner (t : I) : Prop := t ≠ 0 ∧ t ≠ 1

theorem squeeze_inner (hη : 0 < η) (h : η ≤ 1/8) {a : ℝ}
    (hi : inner (squeeze η (clip a))) : |a - 1/2| < η := by
  have h₀ : 0 ≤ a := by
    by_contra! hh
    exact hi.1 (by rw [clip_lo hh.le,squeeze_zero hη h])
  have h₁ : a ≤ 1 := by
    by_contra! hh
    exact hi.2 (by rw [clip_hi hh.le,squeeze_one hη h])
  have he : (clip a).val = a := congrArg Subtype.val (clip_val ⟨a,h₀,h₁⟩)
  rw [← he]
  exact abs_lt.mpr ⟨lt_of_not_ge (fun e => hi.1 (squeeze_low hη e)),
    lt_of_not_ge (fun e => hi.2 (squeeze_high hη e))⟩

theorem small_tilt (hη : 0 < η) (h : η ≤ 1/8) (t q : I) (a : ℝ) (ha : |a| < 1/8)
    (hi : inner (squeeze η (clip (t.val+q.val*a)))) : |t.val - 1/2| ≤ 1/4 := by
  have hq : |q.val*a| ≤ 1/8 := by
    rw [abs_mul,abs_of_nonneg q.property.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) q.property.2).trans ha.le
  obtain ⟨l,r⟩ := abs_lt.mp (squeeze_inner hη h hi)
  obtain ⟨b,e⟩ := abs_le.mp hq
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Barratt.Height

end

/-! A square with a constant bottom compares the concatenation
along its left and top edges with its right edge. -/
noncomputable section
namespace Barratt.Height

open scoped unitInterval
open Overlap

variable {V : Type} [TopologicalSpace V] {a b d : V}

theorem elbow (p : Path a b) (q : Path b d) (r : Path a d)
    (u : C(I × I,V)) (bot : ∀ t, u (0,t) = a) (top : ∀ t, u (1,t) = q t)
    (left : ∀ s, u (s,0) = p s) (right : ∀ s, u (s,1) = r s) : (p.trans q).Homotopic r := by
  let k (z : I × I) := (blend (z.1,slide true (z.2,1),z.2),
    blend (z.1,slide false (z.2,1),1))
  have hk : Continuous k := by unfold k; fun_prop
  refine ⟨{ toFun := u ∘ k
            continuous_toFun := u.continuous.comp hk
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t
    change u (k (0,t)) = (p.trans q) t
    simp only [k,blend_left,Path.trans_apply]
    split
    · rename_i h
      have e : slide false (t,1) = 0 := by
        change clip (t.val - 1 * (1-t.val)) = 0
        exact clip_lo (by linarith)
      rw [e,left]
      apply congrArg p
      change clip (t.val + 1*t.val) = _
      rw [show t.val + 1*t.val = 2*t.val by ring]
      exact clip_val ⟨2*t.val,by constructor <;> linarith [t.property.1]⟩
    · rename_i h
      have e : slide true (t,1) = 1 := by
        change clip (t.val + 1*t.val) = 1
        exact clip_hi (by linarith)
      rw [e,top]
      apply congrArg q
      change clip (t.val - 1 * (1-t.val)) = _
      rw [show t.val - 1*(1-t.val) = 2*t.val-1 by ring]
      exact clip_val ⟨2*t.val-1,by constructor <;> linarith [t.property.2]⟩
  · intro t
    change u (k (1,t)) = r t
    simp only [k,blend_right,right]
  · rintro t s (rfl|rfl)
    · change u (k (t,0)) = (p.trans q) 0
      simp only [k,slide_zero,blend_same,bot,Path.source]
    · change u (k (t,1)) = (p.trans q) 1
      simp only [k,slide_one,blend_same,right,Path.target]

def startPart (γ : Path a b) (t : I) : Path a (γ t) :=
  (γ.subpath 0 t).cast γ.source.symm rfl

theorem startPart_trans (γ : Path a b) (t u : I) :
    ((startPart γ t).trans (γ.subpath t u)).Homotopic (startPart γ u) :=
  ⟨Path.Homotopy.subpathTransSubpath γ 0 t u⟩

theorem startPart_zero (γ : Path a b) (t : I) : startPart γ 0 t = a := by
  change γ.subpath 0 0 t = a
  rw [Path.subpath_self]
  exact γ.source

theorem startPart_one (γ : Path a b) (t : I) : startPart γ 1 t = γ t := by
  change γ.subpath 0 1 t = _
  rw [Path.subpath_zero_one]
  rfl

end Barratt.Height

end
