import Barratt.Space

/-!
# Pinching away the bottom Moore cell

The map on the reduced cone sends the cone variable to the meridian of
the suspension. It collapses the attached circle pointwise. Smashing with
the projective plane and suspending preserve this strict equality.
-/

noncomputable section
namespace Barratt

open scoped unitInterval

private def pinchFormula : Circle ⊕ I × Circle → S1.sus.carrier :=
  Sum.elim (fun _ => S1.sus.pt) S1.meridian

private theorem pinch_respects (a b) (h : ConeRel a b) :
    pinchFormula a = pinchFormula b := by
  cases h with
  | attach z => exact S1.meridian_base 0 z (Or.inl rfl)
  | tip z => exact S1.meridian_base 1 z (Or.inr (Or.inl rfl))
  | base s => exact S1.meridian_base s S1.pt (Or.inr (Or.inr rfl))

def pinchMoore : Based.Map Moore2 S1.sus where
  f := ⟨Quot.lift pinchFormula pinch_respects, continuous_quot_lift _
    (continuous_const.sumElim S1.meridian.continuous)⟩
  base := rfl

theorem pinchMoore_bottom (z : S1.carrier) :
    pinchMoore.f (bottom.f z) = S1.sus.pt := rfl

theorem pinchMoore_cone (t : I) (z : Circle) :
    pinchMoore.f (Quot.mk ConeRel (.inr (t,z))) = S1.meridian (t,z) := rfl

theorem pinchMoore_surjective : Function.Surjective pinchMoore.f := by
  intro y
  refine Quot.inductionOn y ?_
  rintro ⟨t,z⟩
  exact ⟨Quot.mk ConeRel (.inr (t,z)), pinchMoore_cone t z⟩

namespace Based

variable {A B C : Based} (u : A.Map B) (v : B.Map C)
  (h : ∀ a, v.f (u.f a) = C.pt)

theorem smashRight_surjective (hs : Function.Surjective u.f) (D : Based) :
    Function.Surjective (smashRight u D).f := by
  intro y
  refine Quot.inductionOn y ?_
  rintro ⟨b,d⟩
  obtain ⟨a, rfl⟩ := hs b
  exact ⟨Quot.mk _ (a,d), rfl⟩

theorem suspMap_surjective (hs : Function.Surjective u.f) (n : Nat) :
    Function.Surjective (suspMap u n).f := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    intro y
    refine Quot.inductionOn y ?_
    rintro ⟨t,b⟩
    obtain ⟨a,rfl⟩ := ih b
    exact ⟨(A.susp n).meridian (t,a), rfl⟩

include h in
theorem smashRight_composite_base (D : Based) (x : (A.smash D).carrier) :
    (smashRight v D).f ((smashRight u D).f x) = (C.smash D).pt := by
  refine Quot.inductionOn x ?_
  rintro ⟨a,d⟩
  exact Quot.sound ⟨Or.inl (h a), Or.inl rfl⟩

include h in
theorem suspMap_composite_base (n : Nat) (x : (A.susp n).carrier) :
    (suspMap v n).f ((suspMap u n).f x) = (C.susp n).pt := by
  induction n with
  | zero => exact h x
  | succ n ih =>
    refine Quot.inductionOn x ?_
    rintro ⟨t,a⟩
    exact (C.susp n).meridian_base t _ (Or.inr (Or.inr (ih a)))

end Based

/-- The target models the suspension of the top Moore quotient of Y. -/
def Q := (S1.sus.smash HP2).susp 19

def pinch : Based.Map X Q := Based.suspMap (Based.smashRight pinchMoore HP2) 19

theorem pinch_surjective : Function.Surjective pinch.f :=
  Based.suspMap_surjective (Based.smashRight pinchMoore HP2)
    (Based.smashRight_surjective pinchMoore pinchMoore_surjective HP2) 19

theorem pinch_inclusion (a : SigmaA.carrier) : pinch.f (inclusion.f a) = Q.pt :=
  Based.suspMap_composite_base (Based.smashRight bottom HP2)
    (Based.smashRight pinchMoore HP2)
    (Based.smashRight_composite_base bottom pinchMoore pinchMoore_bottom HP2) 19 a

end Barratt
