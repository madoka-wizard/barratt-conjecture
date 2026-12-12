import Barratt.Sphere.CellSource

/-!
# Reduction to normalization on a fundamental sphere

The characteristic chart has 24, 23, 27 and 27 coordinates in letter
order. We place its factors in physical order (1,3),(2,4). The cube
descends to a homeomorphism with the source of the characteristic map.
This makes it possible to state the remaining homological normalization
without any reference to the comparison sphere or even to Φ.
-/
noncomputable section
namespace Barratt.CellMap
open CubeMap Sphere

def chartB : Rep CellAxes.B B :=
  Chart.susp 18 (Chart.smash (Chart.meridian Chart.one) Chart.four)
def chartA : Rep CellAxes.A A :=
  Chart.susp 18 (Chart.smash Chart.one Chart.four)
def chartC : Rep CellAxes.C Cc :=
  Chart.susp 18 (Chart.smash Chart.one (Chart.reverseMeridian Chart.seven))

def fundamental : Rep I101 Source :=
  Chart.reindex CellAxes.axes
    (Chart.smash (Chart.smash chartB chartC) (Chart.smash chartA chartC))

theorem good : Chart.Good fundamental := by
  have hb : Chart.Good chartB :=
    Chart.susp_good 18 _ (Chart.smash_good _ _ (Chart.meridian_good _ Chart.one_good)
      Chart.four_good)
  have ha : Chart.Good chartA :=
    Chart.susp_good 18 _ (Chart.smash_good _ _ Chart.one_good Chart.four_good)
  have hc : Chart.Good chartC :=
    Chart.susp_good 18 _ (Chart.smash_good _ _ Chart.one_good
      (Chart.reverseMeridian_good _ Chart.seven_good))
  exact Chart.reindex_good _ _ (Chart.smash_good _ _
    (Chart.smash_good _ _ hb hc) (Chart.smash_good _ _ ha hc))

def homeo : (sphere I101).carrier ≃ₜ Source.carrier := by
  letI := source_t2
  exact Chart.homeo fundamental good

theorem homeo_base : homeo (sphere I101).pt = Source.pt := (descend fundamental).base

theorem homeo_cube (y) : homeo (Quot.mk _ y) = fundamental y := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem representative : post characteristic fundamental = ReadCell.basic := by
  apply GenLoop.ext
  intro y
  rfl

theorem projected :
    induced I101 ReadCell.collapse (cl Relative.top) =
      induced I101 characteristic (cl fundamental) := by
  rw [ReadCell.projected,induced_cl,representative]

/-- The two remaining properties concern a homology coordinate of the
projected target. Normalization is required on a sphere chart, and
projection is required for all input classes, independently of Φ. -/
structure Normalization (source : Group101 Cofiber.Top → James.Word → Int) where
  degree : Group101 ReadCell.Target → Int
  natural : ∀ a, source a James.bacc % 2 =
    degree (induced I101 ReadCell.collapse a) % 2
  unit : ∀ g : Rep I101 Source, Chart.Good g →
    degree (induced I101 characteristic (cl g)) % 2 = 1

theorem degree_top {source : Group101 Cofiber.Top → James.Word → Int}
    (n : Normalization source) : source (cl Relative.top) James.bacc % 2 = 1 := by
  rw [n.natural,projected]
  exact n.unit _ good

end Barratt.CellMap

namespace Barratt

/-- Detect the canonical class, without quantifying over group models
or choosing any of the geometric representatives externally. -/
theorem Actual.detected {j : JamesIso} {b : Bottom}
    (h : Relative.Coordinates Actual.assembly j b)
    (n : CellMap.Normalization h.source) :
    test b (j.toJames Actual.x) = 1 :=
  (Relative.read_coefficient h Actual.filling).trans (CellMap.degree_top n)

theorem Actual.eight_ne_one (s : Stable) (w : Words)
    (u : Comparison s w) (j : JamesIso) (h : Relative.Coordinates Actual.assembly j w.bottom)
    (n : CellMap.Normalization h.source) : Actual.x ^ 8 ≠ 1 :=
  obstruction_in_X u j _ Actual.projected (Actual.detected h n)

theorem exists_witness_of_normalization (s : Stable) (w : Words)
    (u : Comparison s w) (j : JamesIso) (h : Relative.Coordinates Actual.assembly j w.bottom)
    (n : CellMap.Normalization h.source) :
    ∃ x : HomotopyGroup.Pi 102 X.carrier X.pt, x ^ 8 ≠ 1 :=
  ⟨Actual.x,Actual.eight_ne_one s w u j h n⟩

end Barratt
