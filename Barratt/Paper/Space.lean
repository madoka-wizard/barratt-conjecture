import Barratt.Fold.Sweep

/-! The precise smash product in the paper. Its Moore factor is the
cone on the map of the 20-sphere represented by four copies of the
identity. The 20 axes consist of one angle and 19 suspension times. -/
noncomputable section
namespace Barratt.Paper

open scoped unitInterval
open CubeMap
open Fold (Times Box chart chart_zero F double_square)

abbrev angle : Fold.Axis := none
abbrev outer : Fold.Axis := some 0
abbrev S20 := sphere Fold.Axis
abbrev P21 := moore angle 2
def space := P21.smash HP2

theorem dimension : Fintype.card Fold.Axis = 20 := by simp [Fold.Axis]

def attach : S20.Map S20 := descend (repeatDouble angle 2 universal)

theorem degree_four :
    cl (post attach universal) = cl (universal (N := Fold.Axis)) ^ 4 :=
  cl_repeat angle 2 universal

def wind (t : Times) := Function.update t angle (Slot.fold (Slot.fold (t angle)))

theorem attach_val (t : Times) : attach.f (universal t) = universal (wind t) :=
  Slot.repeatDouble_two angle universal t

theorem chart_wind (t : Times) (x : HP2.carrier) :
    F.val (chart (t,x)) = chart (wind t,x) := double_square angle t x

def floor : C(Times,P21.carrier) :=
  (lower angle 2).f.comp (universal (N := Fold.Axis)).val

def roof : C(I × Times,P21.carrier) :=
  ⟨fun z => Quot.mk (CubeMap.Rel angle 2) (.inr z),continuous_quot_mk.comp continuous_inr⟩

theorem floor_side (t : Times) (h : t ∈ Cube.boundary Fold.Axis) : floor t = P21.pt :=
  (congrArg (lower angle 2).f (universal.property t h)).trans (lower angle 2).base

theorem roof_side (s : I) (t : Times) (h : t ∈ Cube.boundary Fold.Axis) :
    roof (s,t) = P21.pt := Quot.sound (.side s t h)

theorem roof_floor (t : Times) : roof (0,t) = floor (wind t) := by
  change _ = (lower angle 2).f (universal (wind t))
  rw [← attach_val]
  exact Quot.sound (.attach t)

theorem roof_tip (t : Times) : roof (1,t) = P21.pt := Quot.sound (.tip t)

def low : C(Box,space.carrier) := ⟨fun z => P21.pair HP2 (floor z.1,z.2),by fun_prop⟩
def high : C(Box × I,space.carrier) :=
  ⟨fun z => P21.pair HP2 (roof (z.2,z.1.1),z.1.2),by fun_prop⟩

theorem low_base (z : Box) (h : chart z = SigmaA.pt) : low z = space.pt := by
  change P21.pair HP2 (floor z.1,z.2) = _
  rcases (chart_zero z.1 z.2).mp h with e|e
  · rw [floor_side _ e,Based.pair_left]; rfl
  · rw [e,Based.pair_right]; rfl

theorem high_base (s : I) (z : Box) (h : chart z = SigmaA.pt) :
    high (z,s) = space.pt := by
  change P21.pair HP2 (roof (s,z.1),z.2) = _
  rcases (chart_zero z.1 z.2).mp h with e|e
  · rw [roof_side _ _ e,Based.pair_left]; rfl
  · rw [e,Based.pair_right]; rfl

theorem cover (z : space.carrier) :
    (∃ t x, z = low (t,x)) ∨ ∃ s t x, z = high ((t,x),s) := by
  refine Quot.inductionOn z ?_
  rintro ⟨y,x⟩
  refine Quot.inductionOn y ?_
  rintro (v|⟨s,t⟩)
  · refine Quot.inductionOn v ?_
    intro t
    exact .inl ⟨t,x,rfl⟩
  · exact .inr ⟨s,t,x,rfl⟩

end Barratt.Paper
