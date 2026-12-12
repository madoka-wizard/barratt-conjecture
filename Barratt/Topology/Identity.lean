import Barratt.Space
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic

/-!
# The identity of the suspension

This part is independent of the construction of the class in π₁₀₂.
The operation on [ΣA,ΣA] is loop concatenation in the space of pointed
maps A → ΣA. Multiplication in this group means suspension addition,
not composition. For the counterexample A = Y is compact Hausdorff.
-/

noncomputable section
namespace Barratt

open scoped unitInterval

def pointedMaps (A B : Based) : Based where
  carrier := {f : C(A.carrier,B.carrier) // f A.pt = B.pt}
  pt := ⟨ContinuousMap.const _ _, rfl⟩

abbrev IdGroup (A : Based) :=
  FundamentalGroup (pointedMaps A A.sus).carrier (pointedMaps A A.sus).pt

/-- The adjoint of the identity sends t to the entire meridian slice at t. -/
def idLoop (A : Based) :
    Path (pointedMaps A A.sus).pt (pointedMaps A A.sus).pt where
  toFun t := ⟨A.meridian.curry t, A.meridian_base t _ (Or.inr (Or.inr rfl))⟩
  continuous_toFun := A.meridian.curry.continuous.subtype_mk _
  source' := Subtype.ext (ContinuousMap.ext fun a => A.meridian_base 0 a (Or.inl rfl))
  target' := Subtype.ext (ContinuousMap.ext fun a => A.meridian_base 1 a (Or.inr (Or.inl rfl)))

def idClass (A : Based) : IdGroup A :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (idLoop A))

/-- The stable part of §1. E₄ and E₂ are endomorphism groups of S/4 and
S/2 under addition. For the two arrows ρ and ι, sandwich is ι ∘ (−) ∘ ρ.
Each res reads the bottom degree. The top maps factor through the pinch.
The groups P₄ and P₂ model π₁ of the two Moore spectra, P the sphere stem.
The kernel conditions are the two instances of cofiber exactness. -/
structure MooreDiagram where
  E₄ : Type
  E₂ : Type
  P : Type
  P₄ : Type
  P₂ : Type
  [e₄ : AddCommGroup E₄]
  [e₂ : AddCommGroup E₂]
  [p : AddCommGroup P]
  [p₄ : AddCommGroup P₄]
  [p₂ : AddCommGroup P₂]
  id₄ : E₄
  id₂ : E₂
  res₄ : E₄ →+ ZMod 4
  res₂ : E₂ →+ ZMod 2
  id₄_bottom : res₄ id₄ = 1
  id₂_bottom : res₂ id₂ = 1
  top₄ : P₄ →+ E₄
  top₂ : P₂ →+ E₂
  exact₄ : ∀ f, res₄ f = 0 → ∃ x, top₄ x = f
  exact₂ : ∀ f, res₂ f = 0 → ∃ x, top₂ x = f
  b₄ : P →+ P₄
  b₂ : P →+ P₂
  onto₄ : Function.Surjective b₄
  onto₂ : Function.Surjective b₂
  eta : ∀ x : P, x + x = 0
  iota : P₂ →+ P₄
  bottom_iota : ∀ x, iota (b₂ x) = b₄ (x + x)
  sandwich : E₂ →+ E₄
  bottom_degree : res₄ (sandwich id₂) = 2
  through_top : ∀ z, iota z = 0 → sandwich (top₂ z) = 0

attribute [instance] MooreDiagram.e₄ MooreDiagram.e₂ MooreDiagram.p
  MooreDiagram.p₄ MooreDiagram.p₂

namespace MooreDiagram

theorem iota_zero (d : MooreDiagram) (z : d.P₂) : d.iota z = 0 := by
  obtain ⟨x, rfl⟩ := d.onto₂ z
  rw [d.bottom_iota, d.eta, map_zero]

theorem top_double (d : MooreDiagram) (f : d.E₄) (hf : d.res₄ f = 0) : f + f = 0 := by
  obtain ⟨z, rfl⟩ := d.exact₄ f hf
  obtain ⟨x, rfl⟩ := d.onto₄ z
  rw [← map_add, ← map_add, d.eta, map_zero, map_zero]

theorem sandwich_double (d : MooreDiagram) :
    d.sandwich d.id₂ + d.sandwich d.id₂ = 0 := by
  have ht : d.res₂ (d.id₂ + d.id₂) = 0 := by
    rw [map_add, d.id₂_bottom]
    decide
  obtain ⟨z, hz⟩ := d.exact₂ _ ht
  rw [← map_add, ← hz]
  exact d.through_top z (d.iota_zero z)

/-- The stable Moore identity is annihilated by four. -/
theorem four (d : MooreDiagram) : 4 • d.id₄ = 0 := by
  have hr : d.res₄ (d.sandwich d.id₂ - (d.id₄ + d.id₄)) = 0 := by
    rw [map_sub, map_add, d.id₄_bottom, d.bottom_degree]
    decide
  have h := d.top_double _ hr
  rw [sub_add_sub_comm, d.sandwich_double, zero_sub, neg_eq_zero] at h
  rw [show (4 : Nat) = 2 * 2 from rfl, mul_smul, two_smul, two_smul]
  exact h

end MooreDiagram

/-- Stabilization on X is injective in the Freudenthal range. The stable
identity is obtained by smashing id₄ with HP² and shifting. The last two
fields record the action on the integral homology generator in degree 24. -/
structure IdentityInput where
  d : MooreDiagram
  stableX : Type
  [stableGroup : AddCommGroup stableX]
  smash : d.E₄ →+ stableX
  stabilize : IdGroup Y →* Multiplicative stableX
  injective : Function.Injective stabilize
  natural : stabilize (idClass Y) = Multiplicative.ofAdd (smash d.id₄)
  h₂₄ : IdGroup Y →* Multiplicative (ZMod 4)
  generator : h₂₄ (idClass Y) = Multiplicative.ofAdd 1

attribute [instance] IdentityInput.stableGroup

theorem identity_four (a : IdentityInput) : idClass Y ^ 4 = 1 := by
  apply a.injective
  rw [map_pow, a.natural, map_one, ← ofAdd_nsmul, ← map_nsmul, a.d.four, map_zero]
  rfl

theorem identity_two_ne_one (a : IdentityInput) : idClass Y ^ 2 ≠ 1 := by
  intro h
  have hh := congrArg a.h₂₄ h
  rw [map_pow, map_one a.h₂₄, a.generator] at hh
  exact (by decide : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 ≠ 1) hh

theorem identity_order_of_geometry (a : IdentityInput) : orderOf (idClass Y) = 4 :=
  orderOf_eq_prime_pow (p := 2) (n := 1) (identity_two_ne_one a) (identity_four a)

end Barratt
