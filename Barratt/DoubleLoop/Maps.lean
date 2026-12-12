import Barratt.DoubleLoop.Strong

/-! Failure of the formulations for the image of a map and for the
power map composed with its double loop. The identity suffices. -/
noncomputable section
namespace Barratt.Double

open scoped unitInterval
open CubeMap LoopFam

def adjointPath {A D : Based} (u : A.sus.Map D) :
    Path (pointedMaps A D).pt (pointedMaps A D).pt where
  toFun t := ⟨(u.f.comp A.meridian).curry t,
    (congrArg u.f (A.meridian_base _ _ (.inr (.inr rfl)))).trans u.base⟩
  continuous_toFun := (u.f.comp A.meridian).curry.continuous.subtype_mk _
  source' := Fold.hom_ext fun _ => (congrArg u.f (A.meridian_base _ _ (.inl rfl))).trans u.base
  target' := Fold.hom_ext fun _ => (congrArg u.f (A.meridian_base _ _ (.inr (.inl rfl)))).trans
    u.base

def mapClass {A D : Based} (u : A.sus.Map D) :
    FundamentalGroup (pointedMaps A D).carrier (pointedMaps A D).pt :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (adjointPath u))

def ImageBound : Prop :=
  ∀ (A D : Based), ConnectedSpace A.carrier →
    ∀ (p r : ℕ), p.Prime → ∀ u : A.sus.sus.Map D, orderOf (mapClass u) = p^r →
      ∀ (k : ℕ) (x : HomotopyGroup.Pi (k+1) A.sus.sus.carrier A.sus.sus.pt),
        induced (Fin (k+1)) u x ^ (p^(r+1)) = 1

def StrongMapBound : Prop :=
  ∀ (A D : Based), ConnectedSpace A.carrier →
    ∀ (p r : ℕ), p.Prime → ∀ u : A.sus.sus.Map D, orderOf (mapClass u) = p^r →
      ((powerMap (loops D) (p^(r+1))).comp (loopMap (loopMap u)).f).Homotopic
        (unit _ (loops D))

def identity : Z.sus.sus.Map Z.sus.sus := ⟨ContinuousMap.id _,rfl⟩

theorem identity_class : mapClass identity = idClass Y := rfl

theorem induced_id (x : Pi102) : induced (Fin 102) identity x = x :=
  Quotient.inductionOn x fun _ => rfl

theorem loop_id : (loopMap (loopMap identity)).f = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro p
  apply Path.ext
  funext t
  exact Path.ext rfl

theorem image_refutation : ¬ ImageBound := by
  intro h
  letI := Z_pathConnected
  have E := h Z Z.sus.sus inferInstance 2 2 Nat.prime_two identity identity_order 101 Actual.x
  exact Actual.eight_nonzero ((congrArg (fun z : Pi102 => z ^ 8) (induced_id Actual.x).symm).trans E)

theorem strong_map_refutation : ¬ StrongMapBound := by
  intro h
  letI := Z_pathConnected
  have E := h Z Z.sus.sus inferInstance 2 2 Nat.prime_two identity identity_order
  rw [loop_id,ContinuousMap.comp_id] at E
  exact power_not_null E

end Barratt.Double
