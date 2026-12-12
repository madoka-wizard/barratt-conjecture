import Barratt.Paper.Space

/-! Mapping the suspended cone onto the smash of the Moore cone with
the quaternionic projective plane. -/
noncomputable section
namespace Barratt.Paper

open scoped unitInterval
open Fold (V_t2 Times chart chart_collapse F cap movie)
attribute [local instance] V_t2 HP2_compact

def baseMap : SigmaA.Map space :=
  chart_collapse.descendMap (D := SigmaA) (E := space) low low_base

theorem base_eval (t : Times) (x : HP2.carrier) :
    baseMap.f (chart (t,x)) = low (t,x) :=
  chart_collapse.descendMap_apply (D := SigmaA) (E := space) _ _ _

def line : SigmaA.Map (movie space) :=
  chart_collapse.descendMap (D := SigmaA) (E := movie space) high.curry
    (fun z hz => ContinuousMap.ext fun s => high_base s z hz)

def topMap : C(I × SigmaA.carrier,space.carrier) :=
  let u : C(SigmaA.carrier,C(I,space.carrier)) := line.f
  ⟨fun z => u z.2 z.1,by fun_prop⟩

theorem top_eval (s : I) (t : Times) (x : HP2.carrier) :
    topMap (s,chart (t,x)) = high ((t,x),s) := by
  have E := chart_collapse.descendMap_apply (D := SigmaA) (E := movie space) high.curry
    (fun z hz => ContinuousMap.ext fun u => high_base u z hz) (t,x)
  exact congrArg (fun p : C(I,space.carrier) => p s) E

def cone : Fold.ConeData space where
  low := baseMap.f
  high := topMap
  base := baseMap.base
  side s := congrArg (fun p : C(I,space.carrier) => p s) line.base
  floor z := by
    obtain ⟨⟨t,x⟩,rfl⟩ := chart_collapse.onto z
    rw [top_eval,chart_wind,base_eval]
    exact congrArg (fun y => P21.pair HP2 (y,x)) (roof_floor t)
  tip z := by
    obtain ⟨⟨t,x⟩,rfl⟩ := chart_collapse.onto z
    rw [top_eval]
    change P21.pair HP2 (roof (1,t),x) = _
    rw [roof_tip,Based.pair_left]
    rfl

def toSmash : X.Map space := cone.realise

theorem toSmash_low (t : Times) (x : HP2.carrier) :
    toSmash.f (inclusion.f (chart (t,x))) = low (t,x) :=
  (cone.at_inc _).trans (base_eval t x)

theorem toSmash_high (s : I) (t : Times) (x : HP2.carrier) :
    toSmash.f (cap (s,chart (t,x))) = high ((t,x),s) :=
  (cone.at_cap _ _).trans (top_eval s t x)

theorem toSmash_onto : Function.Surjective toSmash.f := by
  intro z
  rcases Paper.cover z with ⟨t,x,rfl⟩|⟨s,t,x,rfl⟩
  · exact ⟨_,toSmash_low t x⟩
  · exact ⟨_,toSmash_high s t x⟩

end Barratt.Paper
