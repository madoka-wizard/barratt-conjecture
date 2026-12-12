import Barratt.Pairing.Squares

/-! Any eighth-power filling produces an input for the unstable
secondary obstruction, with its top product fixed by a single class. -/
noncomputable section
namespace Barratt.Pairing
open AS Based Bands Hit
open scoped unitInterval
attribute [local instance] Y_compact Y_t2 X_compact X_t2 q_compact q_t2 top_compact top_t2
  Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2


open Sphere
attribute [local instance] Cone.moore_compact Cone.moore_t2 Cone.compact Cone.t2

attribute [local instance] based_nonempty

theorem cup_congr_right {D : Based} {n m : ℕ} (u : Red D F₂ n) (v w : Red D F₂ m)
    (e : value v.co = value w.co) : value (cup u.co v.co) = value (cup u.co w.co) := by
  obtain ⟨z,hz,h⟩ := (eq_value.mp e).based_primitive (v.base.sub w.base)
  apply eq_value.mpr
  rw [← cup_sub_right]
  exact ⟨cup u.co z,fun x => Hopf.product_germ u.base.nil hz.nil (u.closed x) (h x)⟩

variable {k n : ℕ} (f : Extension k)

theorem low_injective (hi : n+4 < 103) (u v : Red (Mapping f) F₂ (n+4))
    (h : value (pull (lowerMap f).f u.co) = value (pull (lowerMap f).f v.co)) :
    value u.co = value v.co := by
  apply eq_value.mpr
  apply low_exact f hi (u.diff v)
  change Exact (pull (lowerMap f).f (u.co - v.co))
  rw [pull_sub]; exact eq_value.mp h

theorem low_trivial {w : Red V F₂ 48} {u : Red (Mapping f) F₂ 48}
    (hu : Carries (lowerMap f) w u) (h : TrivialBelow w 4) :
    TrivialBelow u 4 := by
  intro i hi hg
  rw [zero_value]
  have e : Exact (pull (lowerMap f).f (u.square i).co) := by
    rw [Red.square_pre,← zero_value,(Red.pre (lowerMap f) u).square_congr w hu i]
    exact h i hi hg
  exact Cone.exact_over (n := 46+i) (u.square i).closed
    (by rw [show 46+i+3 = 48+i+1 by omega]; exact (u.square i).dim) e
    (by rw [show 46+i+1 = 44+i+3 by omega]; exact lower_window _ (by omega) (by omega))

theorem forced_square (g : Extension 3) (z : Oriented (ZMod 4)) :
    ∃ u : Red (Mapping g) F₂ 48, Carries (lowerMap g) (first z.geometric.toLetters) u ∧
      TrivialBelow u 4 ∧ ¬ Exact (cup u.co (u.square 8).co) := by
  obtain ⟨u,v,hu,hv,he⟩ := nonzero_cup g z
  have e : value (u.square 8).co = value v.co := by
    apply low_injective (n := 52) g (by decide)
    rw [Red.square_pre,(Red.pre (lowerMap g) u).square_congr _ hu 8,first_eight]
    exact hv.symm
  refine ⟨u,hu,low_trivial g hu (first_low z),fun h => he ?_⟩
  rw [← zero_value,← cup_congr_right u _ _ e]
  exact zero_value.mpr h

theorem exclude_square (h : ∀ (g : Extension 3) (u : Red (Mapping g) F₂ 48),
    TrivialBelow u 4 → Exact (cup u.co (u.square 8).co)) : Actual.x ^ 8 ≠ 1 := by
  intro e
  obtain ⟨g⟩ := Hit.extend (k := 3) e
  obtain ⟨u,_,hu,hp⟩ := forced_square g Oriented.mod4
  exact hp (h g u hu)

end Barratt.Pairing
