import Barratt.Projective.Quotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two signed transpositions in homogeneous coordinates. The paths
only use real scalar multiplication and commute with right scaling. -/
noncomputable section
namespace Barratt.Plane
open scoped Quaternion unitInterval

def rot (t : I) (a b : ℍ) := (1-(t:ℝ)) • a + (t:ℝ) • b
def rot' (t : I) (a b : ℍ) := (1-(t:ℝ)) • b - (t:ℝ) • a

theorem rot_zero {t : I} {a b : ℍ} (h : rot t a b = 0) (k : rot' t a b = 0) :
    a = 0 ∧ b = 0 := by
  let u := 1-(t:ℝ)
  let v := (t:ℝ)
  have he : u*u+v*v ≠ 0 := by
    unfold u v; nlinarith [sq_nonneg ((t:ℝ)-1/2)]
  have l : (u*u+v*v) • a = 0 := by
    calc
      _ = u • rot t a b - v • rot' t a b := by
        change _ = u • (u • a + v • b) - v • (u • b - v • a)
        rw [add_smul,smul_add,smul_sub,smul_comm v u,mul_smul,mul_smul]; abel
      _ = 0 := by rw [h,k,smul_zero,smul_zero,sub_zero]
  have r : (u*u+v*v) • b = 0 := by
    calc
      _ = u • rot' t a b + v • rot t a b := by
        change _ = u • (u • b - v • a) + v • (u • a + v • b)
        rw [add_smul,smul_add,smul_sub,smul_comm v u,mul_smul,mul_smul]; abel
      _ = 0 := by rw [h,k,smul_zero,smul_zero,add_zero]
  exact ⟨(smul_eq_zero.mp l).resolve_left he,(smul_eq_zero.mp r).resolve_left he⟩

theorem rot_mul (a b q : ℍ) (t : I) : rot t (a*q) (b*q) = rot t a b * q := by
  rw [rot,rot,add_mul,smul_mul_assoc,smul_mul_assoc]
theorem rot'_mul (a b q : ℍ) (t : I) : rot' t (a*q) (b*q) = rot' t a b * q := by
  rw [rot',rot',sub_mul,smul_mul_assoc,smul_mul_assoc]

theorem start_line (x : Columns) :
    line (x.val 0) (x.val 1) (x.val 2) (valid x) = Quot.mk rightLine x :=
  congrArg (Quot.mk rightLine) (col_eta x)

def turn01 : Motion where
  a z := rot z.2 (coord 0 z.1) (coord 1 z.1)
  b z := rot' z.2 (coord 0 z.1) (coord 1 z.1)
  c z := coord 2 z.1
  ha := by unfold rot; fun_prop
  hb := by unfold rot'; fun_prop
  hc := by fun_prop
  ok z := by
    intro a b c
    exact valid z.1 (rot_zero a b).1 (rot_zero a b).2 c
  respects := by
    rintro x y ⟨q,hq,e⟩ t
    apply line_scale q hq
    · simp only [coord,e,rot_mul]
    · simp only [coord,e,rot'_mul]
    · exact e _
  start x := by
    apply Eq.trans _ (start_line x)
    apply line_eq <;> simp [rot,rot',coord]

def turn12 : Motion where
  a z := coord 0 z.1
  b z := rot z.2 (coord 1 z.1) (coord 2 z.1)
  c z := rot' z.2 (coord 1 z.1) (coord 2 z.1)
  ha := by fun_prop
  hb := by unfold rot; fun_prop
  hc := by unfold rot'; fun_prop
  ok z := by
    intro a b c
    exact valid z.1 a (rot_zero b c).1 (rot_zero b c).2
  respects := by
    rintro x y ⟨q,hq,e⟩ t
    apply line_scale q hq
    · exact e _
    · simp only [coord,e,rot_mul]
    · simp only [coord,e,rot'_mul]
  start x := by
    apply Eq.trans _ (start_line x)
    apply line_eq <;> simp [rot,rot',coord]

theorem turn01_line {a b c : ℍ} (h : Valid a b c) :
    turn01.finish (line a b c h) = line b (-a) c (fun hb ha => h (neg_eq_zero.mp ha) hb) := by
  rw [Motion.finish_line,Motion.raw,ContinuousMap.coe_mk]
  apply line_eq <;> simp [turn01,rot,rot',coord,col]

theorem turn12_line {a b c : ℍ} (h : Valid a b c) :
    turn12.finish (line a b c h) = line a c (-b) (fun ha hc hb => h ha (neg_eq_zero.mp hb) hc) := by
  rw [Motion.finish_line,Motion.raw,ContinuousMap.coe_mk]
  apply line_eq <;> simp [turn12,rot,rot',coord,col]

end Barratt.Plane

end

/-! A homogeneous cutoff. On the chart with second coordinate one,
the line variable becomes constant outside the ball of radius two.
The last coordinate disappears on a larger neighbourhood. -/
noncomputable section
namespace Barratt.Plane
open scoped Quaternion unitInterval

def size (a b c : ℍ) := ‖a‖ + ‖b‖ + ‖c‖
def leftWt (a b : ℍ) := ‖a‖ + ‖b‖
def midWt (a b : ℍ) := max 0 (2*‖b‖ - ‖a‖)
def lastWt (a b c : ℍ) := max 0 (‖c‖ - ‖a‖ - 3*‖b‖)

def blend (t : I) (s r : ℝ) (x : ℍ) := ((1-(t:ℝ))*s + (t:ℝ)*r) • x

theorem size_pos {a b c : ℍ} (h : Valid a b c) : 0 < size a b c := by
  unfold size
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  have hc := norm_nonneg c
  by_contra! e
  exact h (norm_eq_zero.mp (by linarith)) (norm_eq_zero.mp (by linarith))
    (norm_eq_zero.mp (by linarith))

theorem blend_ne {s r : ℝ} (t : I) {x : ℍ} (hs : 0 < s) (hr : 0 < r) (hx : x ≠ 0) :
    blend t s r x ≠ 0 := by
  apply smul_ne_zero _ hx
  apply ne_of_gt
  rcases t.property.2.eq_or_lt with h|h
  · rw [h]; simpa
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) hs)
      (mul_nonneg t.property.1 hr.le)

theorem weighted_valid (t : I) {a b c : ℍ} (h : Valid a b c) :
    Valid (blend t (size a b c) (leftWt a b) a)
      (blend t (size a b c) (midWt a b) b) (blend t (size a b c) (lastWt a b c) c) := by
  intro x y z
  have hs := size_pos h
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hc : c ≠ 0 := h ha hb
      exact blend_ne t hs (by
        unfold lastWt
        apply lt_of_lt_of_le _ (le_max_right _ _)
        simpa [ha,hb] using norm_pos_iff.mpr hc) hc z
    · exact blend_ne t hs (by
        unfold midWt
        apply lt_of_lt_of_le _ (le_max_right _ _)
        rw [ha,norm_zero,sub_zero]
        exact mul_pos (by norm_num) (norm_pos_iff.mpr hb)) hb y
  · exact blend_ne t hs (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr ha) (norm_nonneg _)) ha x

theorem size_mul (a b c q : ℍ) : size (a*q) (b*q) (c*q) = size a b c * ‖q‖ := by
  simp only [size,norm_mul,add_mul]

theorem left_mul (a b q : ℍ) : leftWt (a*q) (b*q) = leftWt a b * ‖q‖ := by
  simp only [leftWt,norm_mul,add_mul]

theorem mid_mul (a b q : ℍ) : midWt (a*q) (b*q) = midWt a b * ‖q‖ := by
  rw [midWt,midWt,max_mul_of_nonneg _ _ (norm_nonneg _),norm_mul,norm_mul,zero_mul,sub_mul,mul_assoc]

theorem last_mul (a b c q : ℍ) : lastWt (a*q) (b*q) (c*q) = lastWt a b c * ‖q‖ := by
  rw [lastWt,lastWt,max_mul_of_nonneg _ _ (norm_nonneg _),norm_mul,norm_mul,norm_mul,
    zero_mul,sub_mul,sub_mul,mul_assoc]

theorem blend_mul (t : I) (s r : ℝ) (x q : ℍ) :
    blend t (s * ‖q‖) (r * ‖q‖) (x*q) = blend t s r x * (q * (‖q‖ : ℍ)) := by
  rw [blend,blend,← mul_assoc,← mul_assoc,← add_mul,← mul_assoc,Quaternion.mul_coe_eq_smul,
    smul_mul_assoc,smul_smul,mul_comm ‖q‖]

theorem real_ne {r : ℝ} (h : r ≠ 0) : (r : ℍ) ≠ 0 :=
  fun he => h (congrArg (fun x : ℍ => x.re) he)

end Barratt.Plane

end

/-! A self-map homotopic to the identity, adapted to the two affine
coordinates used in computing the intersection. -/
noncomputable section
namespace Barratt.Plane
open HopfCone
open scoped OnePoint Quaternion unitInterval

def amount (x : Columns) := size (coord 0 x) (coord 1 x) (coord 2 x)

def taper : Motion where
  a z := blend z.2 (amount z.1) (leftWt (coord 0 z.1) (coord 1 z.1)) (coord 0 z.1)
  b z := blend z.2 (amount z.1) (midWt (coord 0 z.1) (coord 1 z.1)) (coord 1 z.1)
  c z := blend z.2 (amount z.1) (lastWt (coord 0 z.1) (coord 1 z.1) (coord 2 z.1)) (coord 2 z.1)
  ha := by unfold blend amount size leftWt; fun_prop
  hb := by unfold blend amount size midWt; fun_prop
  hc := by unfold blend amount size lastWt; fun_prop
  ok z := weighted_valid z.2 (valid z.1)
  respects := by
    rintro x y ⟨q,hq,e⟩ t
    apply line_scale (q * (‖q‖ : ℍ)) (mul_ne_zero hq (real_ne (norm_ne_zero_iff.mpr hq)))
    · simp only [amount,coord,e,size_mul,left_mul,blend_mul]
    · simp only [amount,coord,e,size_mul,mid_mul,blend_mul]
    · simp only [amount,coord,e,size_mul,last_mul,blend_mul]
  start x := by
    rw [← start_line x]
    symm
    apply line_scale (amount x : ℍ) (real_ne (size_pos (valid x)).ne')
    all_goals simp [blend,Quaternion.mul_coe_eq_smul,coord]

theorem weighted_end {a b c : ℍ} (h : Valid a b c) :
    Valid (leftWt a b • a) (midWt a b • b) (lastWt a b c • c) := by
  simpa [blend] using weighted_valid 1 h

theorem taper_line {a b c : ℍ} (h : Valid a b c) :
    taper.finish (line a b c h) =
      line (leftWt a b • a) (midWt a b • b) (lastWt a b c • c) (weighted_end h) := by
  rw [Motion.finish_line,Motion.raw,ContinuousMap.coe_mk]
  apply line_eq <;> simp [taper,blend,coord,col]

theorem taper_base : taper.finish HP2.pt = HP2.pt := by
  rw [← line_base (a := 1) (h := fun e _ _ => one_ne_zero e),taper_line]
  apply line_eq <;> simp [leftWt]

def slice : CellMap.S4.Map HP2 :=
  ⟨taper.finish.comp lower,taper_base⟩

theorem slice_far (a : ℍ) (h : 2 ≤ ‖a‖) : slice.f ↑a = HP2.pt := by
  change taper.finish (line a 1 0 (fun _ e _ => one_ne_zero e)) = _
  rw [taper_line]
  have z : midWt a 1 = 0 := by
    rw [midWt,norm_one,mul_one,max_eq_left (sub_nonpos.mpr h)]
  have he : leftWt a 1 • a ≠ 0 :=
    smul_ne_zero (show leftWt a 1 ≠ 0 from by unfold leftWt; rw [norm_one]; linarith)
      (norm_pos_iff.mp (by linarith))
  exact (line_eq (h' := fun e _ _ => he e) rfl (by rw [z,zero_smul]) (smul_zero _)).trans line_base

theorem slice_near {a c : ℍ} (h : Valid a 1 c) (e : ‖c‖ ≤ ‖a‖ + 3) :
    taper.finish (line a 1 c h) = slice.f ↑a := by
  change _ = taper.finish (line a 1 0 (fun _ h _ => one_ne_zero h))
  rw [taper_line,taper_line]
  apply line_eq rfl rfl
  have z : lastWt a 1 c = 0 := by
    rw [lastWt,norm_one,mul_one,max_eq_left]; linarith
  rw [z,zero_smul,smul_zero]

end Barratt.Plane

end

/-! The two deformed projections agree with the two coordinate
slices near the origin. Off this region one of them is the base point. -/
noncomputable section
namespace Barratt.Plane
open HopfCone
open scoped OnePoint Quaternion

def first : C(HP2.carrier, HP2.carrier) := taper.finish.comp turn12.finish
def second : C(HP2.carrier, HP2.carrier) := first.comp turn01.finish

theorem first_homotopic : first.Homotopic (ContinuousMap.id _) :=
  (taper.homotopic.comp (ContinuousMap.Homotopic.refl turn12.finish)).trans turn12.homotopic

theorem second_homotopic : second.Homotopic (ContinuousMap.id _) :=
  (first_homotopic.comp (ContinuousMap.Homotopic.refl turn01.finish)).trans turn01.homotopic

theorem small_first (a b : ℍ) (h : ‖b‖ ≤ ‖a‖+3) : first (affine (a,b)) = slice.f ↑a := by
  change taper.finish (turn12.finish (line a b 1 (fun _ _ he => one_ne_zero he))) = _
  rw [turn12_line]
  exact slice_near _ (by rwa [norm_neg])

theorem small_second (a b : ℍ) (h : ‖a‖ ≤ ‖b‖+3) : second (affine (a,b)) = slice.f ↑b := by
  change first (turn01.finish (line a b 1 (fun _ _ he => one_ne_zero he))) = _
  rw [turn01_line]
  exact small_first b (-a) (by rwa [norm_neg])

theorem far_first (a b : ℍ) (h : 2 ≤ ‖a‖) (e : ‖b‖ ≤ ‖a‖) :
    first (affine (a,b)) = HP2.pt :=
  (small_first _ _ (by linarith)).trans (slice_far _ h)

theorem far_second (a b : ℍ) (h : 2 ≤ ‖b‖) (e : ‖a‖ ≤ ‖b‖) :
    second (affine (a,b)) = HP2.pt :=
  (small_second _ _ (by linarith)).trans (slice_far _ h)

theorem first_zero {a b : ℍ} (h : Valid a b 0) (e : ‖b‖ ≤ ‖a‖) :
    first (line a b 0 h) = HP2.pt := by
  rw [first,ContinuousMap.comp_apply,turn12_line,taper_line]
  have h₀ : a ≠ 0 := by
    intro ha
    rw [ha,norm_zero] at e
    exact h ha (norm_eq_zero.mp (le_antisymm e (norm_nonneg _))) rfl
  have he : leftWt a 0 • a ≠ 0 := smul_ne_zero
    (by simpa [leftWt] using norm_ne_zero_iff.mpr h₀) h₀
  have hz : lastWt a 0 (-b) = 0 := by
    rw [lastWt,norm_neg,norm_zero,max_eq_left]; linarith
  exact (line_eq (h' := fun k _ _ => he k) rfl (smul_zero _) (by rw [hz,zero_smul])).trans line_base

theorem line_zero {a b : ℍ} (h : Valid a b 0) :
    first (line a b 0 h) = HP2.pt ∨ second (line a b 0 h) = HP2.pt := by
  rcases le_total ‖b‖ ‖a‖ with e|e
  · exact .inl (first_zero h e)
  right
  rw [second,ContinuousMap.comp_apply,turn01_line]
  exact first_zero _ (by rwa [norm_neg])

theorem lower_zero (z : S4) : first (lower z) = HP2.pt ∨ second (lower z) = HP2.pt := by
  cases z using OnePoint.rec with
  | infty =>
    rw [lower_base]
    simpa only [line_base] using line_zero (a := 1) (b := 0) (fun e _ _ => one_ne_zero e)
  | coe x => exact line_zero (a := x) (b := 1) (fun _ e _ => one_ne_zero e)

end Barratt.Plane

end
