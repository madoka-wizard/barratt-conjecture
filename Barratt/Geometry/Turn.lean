import Barratt.Topology.Moore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interchanging two coordinates of a cubical sphere

The square is deformed by an affine quarter-turn, with a final projection
to the unit interval in each coordinate. The inverse affine transformation
preserves the open square, so the boundary never enters the interior.
The deformation respects the boundary of any cube. Passing to based
homotopy classes, one transposition therefore gives the group inverse.
-/

noncomputable section
namespace Barratt.Turn

open scoped unitInterval
open CubeMap

private def det (t : I) := (1 - (t : ℝ))^2 + (t : ℝ)^2

private theorem det_pos (t : I) : 0 < det t := by
  unfold det
  nlinarith [sq_nonneg ((t : ℝ) - 1/2)]

private def first (t x y : I) : ℝ :=
  ((1 - (t : ℝ)) * x + (t : ℝ) * y - (t : ℝ) * (1 - (t : ℝ))) / det t

private def second (t x y : I) : ℝ :=
  ((1 - (t : ℝ)) * y + (t : ℝ) * (1 - (x : ℝ)) - (t : ℝ) * (1 - (t : ℝ))) / det t

private theorem inverse₁ (t x y : I) :
    (1 - (t : ℝ)) * first t x y + (t : ℝ) * (1 - second t x y) = (x : ℝ) := by
  unfold first second
  have h := (det_pos t).ne'
  field_simp
  unfold det
  ring

private theorem inverse₂ (t x y : I) :
    (1 - (t : ℝ)) * second t x y + (t : ℝ) * first t x y = (y : ℝ) := by
  unfold first second
  have h := (det_pos t).ne'
  field_simp
  unfold det
  ring

def rotate : C(I × (I × I), I × I) where
  toFun p := (Set.projIcc 0 1 zero_le_one (first p.1 p.2.1 p.2.2),
              Set.projIcc 0 1 zero_le_one (second p.1 p.2.1 p.2.2))
  continuous_toFun := by
    have hc : Continuous det := by unfold det; fun_prop
    unfold first second
    fun_prop (disch := intro x; exact (det_pos _).ne')

theorem rotate_zero (x y : I) : rotate (0,x,y) = (x,y) := by
  simp [rotate, first, second, det]

theorem rotate_one (x y : I) : rotate (1,x,y) = (y, unitInterval.symm x) := by
  simp [rotate, first, second, det, ← unitInterval.coe_symm_eq]

private theorem interior (r : ℝ) (h₀ : Set.projIcc 0 1 zero_le_one r ≠ 0)
    (h₁ : Set.projIcc 0 1 zero_le_one r ≠ 1) : 0 < r ∧ r < 1 :=
  ⟨lt_of_not_ge (fun h => h₀ (Set.projIcc_of_le_left _ h)),
   lt_of_not_ge (fun h => h₁ (Set.projIcc_of_right_le _ h))⟩

private theorem mix (t : I) {a b : ℝ} (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) :
    0 < (1 - (t : ℝ)) * a + (t : ℝ) * b ∧ (1 - (t : ℝ)) * a + (t : ℝ) * b < 1 := by
  have pos (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
      0 < (1 - (t : ℝ)) * u + (t : ℝ) * v := by
    rcases t.property.1.eq_or_lt with h | h
    · simpa [← h] using hu
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) hu.le)
      (mul_pos h hv)
  exact ⟨pos a b ha.1 hb.1, by
    linarith [pos (1-a) (1-b) (sub_pos.mpr ha.2) (sub_pos.mpr hb.2)]⟩

theorem rotate_boundary (t x y : I) (h : x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1) :
    let z := rotate (t,x,y)
    z.1 = 0 ∨ z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1 := by
  by_contra hn
  simp only [not_or] at hn
  have hu := interior (first t x y) hn.1 hn.2.1
  have hv := interior (second t x y) hn.2.2.1 hn.2.2.2
  have hx := mix t hu (show 0 < 1 - second t x y ∧ 1 - second t x y < 1 by
    constructor <;> linarith)
  have hy := mix t hv hu
  rw [inverse₁ t x y] at hx
  rw [inverse₂ t x y] at hy
  rcases h with rfl | rfl | rfl | rfl <;> simp at hx hy

variable {N : Type} [DecidableEq N] {D : Based}

def move (i j : N) (t : I) (y : N → I) : N → I :=
  let z := rotate (t, y i, y j)
  Function.update (Function.update y i z.1) j z.2

theorem move_zero (i j : N) (y : N → I) : move i j 0 y = y := by
  simp [move, rotate_zero]

theorem move_one (i j : N) (y : N → I) : move i j 1 y =
    Function.update (Function.update y i (y j)) j (unitInterval.symm (y i)) := by
  simp [move, rotate_one]

theorem move_continuous (i j : N) :
    Continuous (fun p : I × (N → I) => move i j p.1 p.2) := by
  have hr : Continuous (fun p : I × (N → I) => rotate (p.1,p.2 i,p.2 j)) :=
    rotate.continuous.comp (show Continuous (fun p : I × (N → I) => (p.1,p.2 i,p.2 j))
      from by fun_prop)
  apply continuous_pi
  intro k
  by_cases hj : k = j
  · simp only [move, hj, Function.update_self]
    exact hr.snd
  by_cases hi : k = i
  · subst k
    simp only [move, Function.update_of_ne hj, Function.update_self]
    exact hr.fst
  simp only [move, Function.update_of_ne hj, Function.update_of_ne hi]
  fun_prop

theorem move_boundary (i j : N) (h : i ≠ j) (t : I) (y : N → I)
    (hy : y ∈ Cube.boundary N) : move i j t y ∈ Cube.boundary N := by
  obtain ⟨k,hk⟩ := hy
  by_cases hik : k = i ∨ k = j
  · have hb : y i = 0 ∨ y i = 1 ∨ y j = 0 ∨ y j = 1 := by
      rcases hik with rfl | rfl <;> tauto
    have hr := rotate_boundary t (y i) (y j) hb
    rcases hr with hi | hi | hj | hj
    · exact ⟨i, Or.inl (by simpa only [move, Function.update_of_ne h, Function.update_self])⟩
    · exact ⟨i, Or.inr (by simpa only [move, Function.update_of_ne h, Function.update_self])⟩
    · exact ⟨j, Or.inl (by simpa only [move, Function.update_self])⟩
    · exact ⟨j, Or.inr (by simpa only [move, Function.update_self])⟩
  · have he : move i j t y k = y k := by
      simp only [move, Function.update_of_ne (not_or.mp hik).2, Function.update_of_ne (not_or.mp hik).1]
    exact ⟨k, he.symm ▸ hk⟩

private theorem move_time (i j : N) (t : I) : Continuous (move i j t) :=
  Continuous.comp (f := fun y : N → I => (t,y))
    (g := fun p : I × (N → I) => move i j p.1 p.2) (move_continuous i j)
      (continuous_const.prodMk continuous_id)

private def moving (i j : N) (h : i ≠ j) (g : Rep N D) (t : I) : Rep N D :=
  ⟨g.val.comp ⟨move i j t, move_time i j t⟩,
    fun y hy => g.property (move i j t y) (move_boundary i j h t y hy)⟩

def turn (i j : N) (h : i ≠ j) (g : Rep N D) : Rep N D := moving i j h g 1

theorem turn_apply (i j : N) (h : i ≠ j) (g : Rep N D) (y : N → I) :
    turn i j h g y =
      g (Function.update (Function.update y i (y j)) j (unitInterval.symm (y i))) :=
  congrArg g (move_one i j y)

theorem turn_class (i j : N) (h : i ≠ j) (g : Rep N D) :
    cl (turn i j h g) = cl g := by
  symm
  apply Quotient.sound
  change GenLoop.Homotopic g (turn i j h g)
  refine ⟨{ toFun := fun p => g (move i j p.1 p.2)
            continuous_toFun := g.val.continuous.comp (move_continuous i j)
            map_zero_left := fun y => congrArg g (move_zero i j y)
            map_one_left := fun _ => rfl
            prop' := fun t y hy =>
              (g.property _ (move_boundary i j h t y hy)).trans (g.property _ hy).symm }⟩

def swap (i j : N) (g : Rep N D) : Rep N D :=
  ⟨⟨fun y => g (y ∘ Equiv.swap i j), g.val.continuous.comp
    (continuous_pi (f := fun y => y ∘ Equiv.swap i j) (fun k => continuous_apply _))⟩, by
    rintro y ⟨k,hk⟩
    apply g.property
    exact ⟨(Equiv.swap i j).symm k, by simpa only [Function.comp_apply, Equiv.apply_symm_apply]⟩⟩

theorem swap_apply (i j : N) (g : Rep N D) (y : N → I) :
    swap i j g y = g (y ∘ Equiv.swap i j) := rfl

theorem swap_class [Nonempty N] (i j : N) (h : i ≠ j) (g : Rep N D) :
    cl (swap i j g) = (cl g)⁻¹ := by
  have he : swap i j g = GenLoop.symmAt i (turn i j h g) := by
    apply GenLoop.ext
    intro y
    rw [swap_apply]
    simp only [GenLoop.symmAt, GenLoop.coe_copy, turn_apply]
    apply congrArg g
    funext k
    by_cases hi : k = i
    · subst k
      simp [h, h.symm]
    by_cases hj : k = j
    · subst k
      simp
    simp [hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]
  rw [he, ← turn_class i j h g]
  exact (HomotopyGroup.inv_spec (i := i)).symm

end Barratt.Turn
