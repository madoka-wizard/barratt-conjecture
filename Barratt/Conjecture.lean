import Barratt.Topology.Identity

/-! A point-set version of the conjecture. The identity power is written
on meridian slices, and its nullhomotopy is required to be jointly
continuous and relative to the collapsed locus. The conjecture itself
does not impose a local compactness assumption. -/
noncomputable section
namespace Barratt
open scoped unitInterval

def idMultiple (A : Based) : Nat → Path (pointedMaps A A.sus).pt (pointedMaps A A.sus).pt
  | 0 => Path.refl _
  | k+1 => (idLoop A).trans (idMultiple A k)

theorem multiple_class (A : Based) (n : Nat) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (idMultiple A n)) =
      idClass A ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ k ih => rw [pow_succ, ← ih]; rfl

/-- A based nullhomotopy of the n-fold pinch followed by the fold.
In the domain of H the coordinates are (homotopy time, suspension time)
and the original point of A. -/
structure NullMultiple (A : Based) (n : Nat) where
  H : C((I × I) × A.carrier, A.sus.carrier)
  start : ∀ t a, H ((0,t),a) = (idMultiple A n t).val a
  finish : ∀ t a, H ((1,t),a) = A.sus.pt
  fixed : ∀ s t, H ((s,t), A.pt) = A.sus.pt
  ends : ∀ s t a, t = 0 ∨ t = 1 → H ((s,t),a) = A.sus.pt

theorem null_class_iff (A : Based) [LocallyCompactSpace A.carrier] (n : Nat) :
    idClass A ^ n = 1 ↔ Nonempty (NullMultiple A n) := by
  rw [← multiple_class]
  change Path.Homotopic.Quotient.mk (idMultiple A n) =
    Path.Homotopic.Quotient.mk (Path.refl _) ↔ _
  rw [Path.Homotopic.Quotient.eq]
  constructor
  · rintro ⟨H⟩
    let h : C(I × I, C(A.carrier,A.sus.carrier)) :=
      ⟨fun z => (H z).val, H.continuous.subtype_val⟩
    refine ⟨⟨h.uncurry, ?_, ?_, fun s t => (H (s,t)).property, ?_⟩⟩
    · intro t a
      exact congrArg (fun f : (pointedMaps A A.sus).carrier => f.val a) (H.apply_zero t)
    · intro t a
      exact congrArg (fun f : (pointedMaps A A.sus).carrier => f.val a) (H.apply_one t)
    · rintro s t a (rfl | rfl)
      · exact congrArg (fun f : (pointedMaps A A.sus).carrier => f.val a) (H.source s)
      · exact congrArg (fun f : (pointedMaps A A.sus).carrier => f.val a) (H.target s)
  · rintro ⟨p⟩
    refine ⟨{ toFun := fun st => ⟨p.H.curry st, p.fixed st.1 st.2⟩
              continuous_toFun := p.H.curry.continuous.subtype_mk _
              map_zero_left := fun t => Subtype.ext (ContinuousMap.ext (p.start t))
              map_one_left := fun t => Subtype.ext (ContinuousMap.ext (p.finish t))
              prop' := ?_ }⟩
    intro s t ht
    apply Subtype.ext
    apply ContinuousMap.ext
    intro a
    exact (p.ends s t a ht).trans (p.ends 0 t a ht).symm |>.trans (p.start t a)

/-- Exact positive order under suspension addition. -/
def IdentityOrder (A : Based) (n : Nat) : Prop :=
  0 < n ∧ Nonempty (NullMultiple A n) ∧
    ∀ m, m < n → 0 < m → ¬ Nonempty (NullMultiple A m)

theorem identityOrder_iff (A : Based) [LocallyCompactSpace A.carrier] {n : Nat} (hn : 0 < n) :
    IdentityOrder A n ↔ orderOf (idClass A) = n := by
  rw [orderOf_eq_iff hn]
  simp only [IdentityOrder, hn, true_and, null_class_iff, ne_eq]

/-- Barratt's prediction for positive homotopy groups. All dimensions
are included, by indexing them by k+1. -/
def Conjecture : Prop :=
  ∀ (B : Based), ConnectedSpace B.carrier →
    ∀ p r : Nat, p.Prime → IdentityOrder B.sus (p ^ r) →
      ∀ (k : Nat) (x : HomotopyGroup.Pi (k+1) B.sus.sus.carrier B.sus.sus.pt),
        x ^ (p ^ (r+1)) = 1

theorem refutation_of_witness (hi : IdentityOrder Y 4) (hx : WitnessGoal) : ¬ Conjecture := by
  intro hc
  obtain ⟨x,hx⟩ := hx
  letI : PathConnectedSpace Z.carrier := Z_pathConnected
  exact hx (hc Z inferInstance 2 2 Nat.prime_two hi 101 x)

end Barratt
