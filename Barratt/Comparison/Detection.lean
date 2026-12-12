import Barratt.Sphere.Cut
import Barratt.Sphere.Cofiber
import Barratt.James.RelativeWords

/-!
# Reduction to three homological comparisons on explicit maps

Only one coefficient of the source cell of Φ enters the proof. Projecting
to the quotient of loop spaces removes λ at the level of continuous maps.
The cone cell, commutator and projection are fixed before introducing any
homological data.
-/
noncomputable section
namespace Barratt.Relative

open CubeMap Sphere

/-- The upper sphere of Φ after collapsing its lower cell. -/
def top : Rep I101 Cofiber.Top := cell Cofiber.proj Cofiber.kill

/-- A relative Samelson map. The target collapses loops in ΣA. -/
def bracket (r : Assembly) : Cofiber.Top.Map R :=
  Cofiber.factor (mixed r) (on_bottom r)

theorem bracket_top (r : Assembly) : post (bracket r) top = image r :=
  GenLoop.ext _ _ fun y =>
    Cofiber.factor_proj (mixed r) (on_bottom r) (Phi.filling (y t) (rest y))

theorem cut_formula (r : Assembly) (l : r.construction.Filling) :
    project (r.construction.x l) = (induced I101 (bracket r) (cl top))⁻¹ := by
  rw [comparison,induced_cl,bracket_top]

/-- Word coordinates for the source and relative target. Additivity here
is only needed for inversion. No comparison sphere occurs in these fields. -/
structure Coordinates (r : Assembly) (j : JamesIso) (b : Bottom) where
  source : Group101 Cofiber.Top → James.Word → Int
  target : Group101 R → James.Word → Int
  inverse : ∀ a z, target (a⁻¹) z % 2 = target a z % 2
  projection : ∀ a z, James.total (James.letters z) = 101 →
    James.Letter.b ∈ James.letters z →
    target (induced I101 quotient a) z % 2 = b (j.atY a) z % 2
  samelson : ∀ a z, James.total (James.letters z) = 101 →
    James.Letter.b ∈ James.letters z →
    target (induced I101 (bracket r) a) z % 2 = James.relativeEval (source a) z % 2

variable {r : Assembly} {j : JamesIso} {b : Bottom}

theorem read_coefficient (h : Coordinates r j b) (l : r.construction.Filling) :
    test b (j.toJames (r.construction.x l)) = h.source (cl top) James.bacc % 2 := by
  have hp := h.projection (adjointHom X (r.construction.x l)) James.ccab
    James.bottom_degree (by decide)
  change h.target (project (r.construction.x l)) James.ccab % 2 =
    test b (j.toJames (r.construction.x l)) at hp
  rw [← hp,cut_formula,h.inverse,h.samelson _ _ James.bottom_degree (by decide),
    James.read_bacc]

theorem odd_in_kernel (h : Coordinates r j b) (degree : h.source (cl top) James.bacc % 2 = 1) :
    ∃ x : Pi102, pinchStar x = 1 ∧ test b (j.toJames x) = 1 := by
  obtain ⟨l⟩ := r.contains_sphere
  exact ⟨r.construction.x l,r.projected l,(read_coefficient h l).trans degree⟩

end Barratt.Relative

namespace Barratt

/-- This version requires neither an assumed geometric bracket, a supplied
fiber lift, nor a formula for the difference of two Moore fillings. -/
theorem exists_witness_of_cell (r : Assembly) (s : Stable) (w : Words)
    (u : Comparison s w) (j : JamesIso) (h : Relative.Coordinates r j w.bottom)
    (degree : h.source (CubeMap.cl Relative.top) James.bacc % 2 = 1) :
    ∃ x : HomotopyGroup.Pi 102 X.carrier X.pt, x ^ 8 ≠ 1 := by
  obtain ⟨x,hq,ht⟩ := Relative.odd_in_kernel h degree
  exact ⟨x,obstruction_in_X u j x hq ht⟩

end Barratt
