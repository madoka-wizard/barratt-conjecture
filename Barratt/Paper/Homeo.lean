import Barratt.Paper.Smash

/-! A pointed homeomorphism with the literal smash product. -/
noncomputable section
namespace Barratt.Paper

open scoped unitInterval
open Fold (Times Box chart chart_zero chart_collapse cap cap_base cap_one cap_zero)
open CubeMap
attribute [local instance] HP2_compact HP2_t2

def insertB : C(S20.carrier,C(HP2.carrier,X.carrier)) := by
  let f : C(Box,X.carrier) := inclusion.f.comp chart
  refine ⟨Quot.lift f.curry ?_,continuous_quot_lift _ f.curry.continuous⟩
  intro t u h
  apply ContinuousMap.ext
  intro x
  change inclusion.f (chart (t,x)) = inclusion.f (chart (u,x))
  rw [(chart_zero _ _).mpr (.inl h.1),(chart_zero _ _).mpr (.inl h.2)]

theorem insertB_base (x : HP2.carrier) : insertB S20.pt x = X.pt := by
  change inclusion.f (chart (fun _ => 0,x)) = X.pt
  rw [(chart_zero _ _).mpr (.inl ⟨angle,.inl rfl⟩),inclusion.base]

def insertC : C((I × Times) × HP2.carrier,X.carrier) :=
  ⟨fun z => cap (z.1.1,chart (z.1.2,z.2)),by fun_prop⟩

def insert : C(P21.carrier,C(HP2.carrier,X.carrier)) := by
  refine ⟨Quot.lift (Sum.elim insertB insertC.curry) ?_,
    continuous_quot_lift _ (insertB.continuous.sumElim insertC.curry.continuous)⟩
  intro a b h
  apply ContinuousMap.ext
  intro x
  cases h with
  | attach t =>
    change cap (0,chart (t,x)) = insertB (attach.f (universal t)) x
    rw [cap_zero,chart_wind,attach_val]
    rfl
  | tip t =>
    exact (cap_one (chart (t,x))).trans (insertB_base x).symm
  | side s t ht =>
    change cap (s,chart (t,x)) = insertB S20.pt x
    rw [(chart_zero _ _).mpr (.inl ht),cap_base,insertB_base]

theorem insert_zero (y : P21.carrier) (x : HP2.carrier) (h : y = P21.pt ∨ x = HP2.pt) :
    insert y x = X.pt := by
  rcases h with rfl|rfl
  · exact insertB_base x
  refine Quot.inductionOn y ?_
  rintro (z|⟨s,t⟩)
  · refine Quot.inductionOn z ?_
    intro t
    change inclusion.f (chart (t,HP2.pt)) = X.pt
    rw [(chart_zero _ _).mpr (.inr rfl),inclusion.base]
  · change cap (s,chart (t,HP2.pt)) = X.pt
    rw [(chart_zero _ _).mpr (.inr rfl),cap_base]

def fromSmash : space.Map X where
  f := ⟨Quot.lift insert.uncurry (fun _ _ h =>
    (insert_zero _ _ h.1).trans (insert_zero _ _ h.2).symm),
    continuous_quot_lift _ insert.uncurry.continuous⟩
  base := insertB_base _

theorem fromSmash_low (t : Times) (x : HP2.carrier) :
    fromSmash.f (low (t,x)) = inclusion.f (chart (t,x)) := rfl
theorem fromSmash_high (s : I) (t : Times) (x : HP2.carrier) :
    fromSmash.f (high ((t,x),s)) = cap (s,chart (t,x)) := rfl

theorem from_to (z : X.carrier) : fromSmash.f (toSmash.f z) = z := by
  rcases Fold.cover z with ⟨y,rfl⟩|⟨s,y,rfl⟩
  · obtain ⟨⟨t,x⟩,rfl⟩ := chart_collapse.onto y
    rw [toSmash_low,fromSmash_low]
  · obtain ⟨⟨t,x⟩,rfl⟩ := chart_collapse.onto y
    rw [toSmash_high,fromSmash_high]

theorem to_from (z : space.carrier) : toSmash.f (fromSmash.f z) = z := by
  obtain ⟨y,rfl⟩ := toSmash_onto z
  rw [from_to]

def homeo : X.carrier ≃ₜ (P21.smash HP2).carrier where
  toFun := toSmash.f
  invFun := fromSmash.f
  left_inv := from_to
  right_inv := to_from
  continuous_toFun := toSmash.f.continuous
  continuous_invFun := fromSmash.f.continuous

theorem homeo_base : homeo X.pt = (P21.smash HP2).pt := toSmash.base

end Barratt.Paper
