import Barratt.Topology.Moore

/-! Pairing and exchange on reduced smash products. -/

noncomputable section
namespace Barratt.Based

def pair (A B : Based) : C(A.carrier × B.carrier, (A.smash B).carrier) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

theorem pair_left (A B : Based) (b : B.carrier) :
    A.pair B (A.pt,b) = (A.smash B).pt :=
  Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩

theorem pair_right (A B : Based) (a : A.carrier) :
    A.pair B (a,B.pt) = (A.smash B).pt :=
  Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩

def exchange (A B : Based) : (A.smash B).Map (B.smash A) where
  f := ⟨Quot.map Prod.swap (fun _ _ h => ⟨h.1.symm,h.2.symm⟩),
        continuous_quot_map _ continuous_swap⟩
  base := rfl

theorem exchange_pair (A B : Based) (a : A.carrier) (b : B.carrier) :
    (A.exchange B).f (A.pair B (a,b)) = B.pair A (b,a) := rfl

theorem exchange_twice (A B : Based) (x : (A.smash B).carrier) :
    (B.exchange A).f ((A.exchange B).f x) = x := by
  refine Quot.inductionOn x ?_
  intro p
  rfl

end Barratt.Based
