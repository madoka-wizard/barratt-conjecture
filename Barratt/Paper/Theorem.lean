import Barratt.Paper.Homotopy

/-! The order of the actual identity on the literal smash product,
under addition using the exhibited suspension presentation. -/
noncomputable section
namespace Barratt.Paper

open scoped unitInterval
open Fold (Hom End encode hom_ext)
attribute [local instance] Y_compact Y_t2

/-- Identify the double suspension with the actual smash product. -/
def suspension : Z.sus.sus.carrier ≃ₜ space.carrier := homeo
theorem suspension_base : suspension Z.sus.sus.pt = space.pt := homeo_base

/-- Precompose a pointed endomorphism with the indicated suspension
presentation, then take its adjoint in the space of pointed maps. -/
def adj (f : End space) : Path (pointedMaps Y space).pt (pointedMaps Y space).pt :=
  encode Y space ⟨f.val.comp toSmash.f,by
    rw [ContinuousMap.comp_apply]
    change f.val (suspension Z.sus.sus.pt) = space.pt
    rw [suspension_base,f.property]⟩

def identity : End space := ⟨ContinuousMap.id _,rfl⟩

theorem adj_identity (t : I) (y : Y.carrier) :
    (adj identity t).val y = suspension (Y.meridian (t,y)) := rfl

abbrev SelfGroup :=
  FundamentalGroup (pointedMaps Y space).carrier (pointedMaps Y space).pt

def identityClass : SelfGroup :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (adj identity))

variable {B D : Based}

def post (u : B.Map D) : C(Hom Y B,Hom Y D) :=
  ⟨fun f => ⟨u.f.comp f.val,by rw [ContinuousMap.comp_apply,f.property,u.base]⟩,
    by
      apply Continuous.subtype_mk
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun z : Hom Y B × Y.carrier => u.f (z.1.val z.2))
      fun_prop⟩

theorem post_pt (u : B.Map D) : post u (pointedMaps Y B).pt = (pointedMaps Y D).pt :=
  hom_ext fun _ => u.base

def push (u : B.Map D) := FundamentalGroup.mapOfEq (post u) (post_pt u)

theorem identity_image : push (B := Y.sus) toSmash (idClass Y) = identityClass := by
  unfold push idClass identityClass
  rw [FundamentalGroup.mapOfEq_apply]
  apply congrArg FundamentalGroup.fromPath
  apply congrArg Path.Homotopic.Quotient.mk
  exact Path.ext (funext fun _ => rfl)

theorem identity_back : push (D := Y.sus) fromSmash identityClass = idClass Y := by
  unfold push idClass identityClass
  rw [FundamentalGroup.mapOfEq_apply]
  apply congrArg FundamentalGroup.fromPath
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  funext t
  exact hom_ext fun y => from_to (Y.meridian (t,y))

theorem identity_order : orderOf identityClass = 4 := by
  apply orderOf_eq_prime_pow (p := 2) (n := 1)
  · intro h
    change identityClass ^ 2 = 1 at h
    apply identity_twice_nonzero
    rw [← identity_back,← map_pow,h,map_one]
  · change identityClass ^ 4 = 1
    rw [← identity_image,← map_pow,Fold.four,map_one]

/-- The assertion of the paper for the literal reduced smash product.
Both powers are computed from the standard operations on homotopy classes. -/
theorem main :
    orderOf identityClass = 4 ∧
    Monoid.exponent (HomotopyGroup.Pi 102 (P21.smash HP2).carrier (P21.smash HP2).pt) = 16 ∧
    orderOf x = 16 ∧ x ^ 8 ≠ 1 :=
  ⟨identity_order,exponent,order,eight_nonzero⟩

end Barratt.Paper
