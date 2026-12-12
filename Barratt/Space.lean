import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Complex.Circle

/-!
Point-set model for the four-cell space, with the Moore attaching map on
the circle. All quotients have their quotient topology. We use the suspension
coordinate on the outside as in §5 of the paper.
-/

noncomputable section
namespace Barratt

open scoped unitInterval Quaternion

structure Based where
  carrier : Type
  [top : TopologicalSpace carrier]
  pt : carrier

attribute [instance] Based.top

namespace Based

structure Map (A B : Based) where
  f : C(A.carrier, B.carrier)
  base : f A.pt = B.pt

def collapse (A : Based) (p : A.carrier → Prop) : Based where
  carrier := Quot (fun a b => p a ∧ p b)
  pt := Quot.mk _ A.pt

def smash (A B : Based) : Based :=
  collapse ⟨A.carrier × B.carrier, (A.pt,B.pt)⟩ (fun z => z.1 = A.pt ∨ z.2 = B.pt)

def smashRight {A B : Based} (u : Map A B) (D : Based) :
    Map (A.smash D) (B.smash D) where
  f := ⟨Quot.map (fun p : A.carrier × D.carrier => (u.f p.1, p.2)) (by
          intro a b h
          have aux (z : A.carrier × D.carrier) (hz : z.1 = A.pt ∨ z.2 = D.pt) :
              u.f z.1 = B.pt ∨ z.2 = D.pt :=
            hz.imp (fun e => (congrArg u.f e).trans u.base) id
          exact ⟨aux a h.1, aux b h.2⟩), continuous_quot_map _ (by fun_prop)⟩
  base := by
    change Quot.mk _ (u.f A.pt, D.pt) = Quot.mk _ (B.pt,D.pt)
    rw [u.base]

def sus (A : Based) : Based :=
  collapse ⟨I × A.carrier, (0,A.pt)⟩ (fun z => z.1 = 0 ∨ z.1 = 1 ∨ z.2 = A.pt)

def meridian (A : Based) : C(I × A.carrier, A.sus.carrier) :=
  ⟨Quot.mk _ , continuous_quot_mk⟩

theorem meridian_base (A : Based) (t : I) (a : A.carrier)
    (h : t = 0 ∨ t = 1 ∨ a = A.pt) : A.meridian (t,a) = A.sus.pt :=
  Quot.sound ⟨h, Or.inl rfl⟩

theorem sus_pathConnected (A : Based) : PathConnectedSpace A.sus.carrier := by
  have join : ∀ z : A.sus.carrier, Joined A.sus.pt z := by
    intro z
    refine Quot.inductionOn z ?_
    rintro ⟨t,a⟩
    let q : Path (0 : I) t := (Path.id.map (f := fun s : I => s * t)
      (by fun_prop)).cast (by simp) (by simp)
    exact ⟨(q.map (f := fun s => A.meridian (s,a)) (by fun_prop)).cast
      (A.meridian_base 0 a (Or.inl rfl)).symm rfl⟩
  exact ⟨⟨A.sus.pt⟩, fun x y => (join x).symm.trans (join y)⟩

def susMap {A B : Based} (u : Map A B) : Map A.sus B.sus where
  f := ⟨Quot.map (fun p : I × A.carrier => (p.1, u.f p.2)) (by
          intro a b h
          have aux (z : I × A.carrier) (hz : z.1 = 0 ∨ z.1 = 1 ∨ z.2 = A.pt) :
              z.1 = 0 ∨ z.1 = 1 ∨ u.f z.2 = B.pt :=
            hz.imp id (fun hz' => hz'.imp id (fun e => (congrArg u.f e).trans u.base))
          exact ⟨aux a h.1, aux b h.2⟩), continuous_quot_map _ (by fun_prop)⟩
  base := B.meridian_base 0 _ (Or.inl rfl)

def susp (A : Based) : Nat → Based
  | 0 => A
  | n+1 => (A.susp n).sus

def suspMap {A B : Based} (u : Map A B) :
    (n : Nat) → Map (A.susp n) (B.susp n)
  | 0 => u
  | n+1 => susMap (suspMap u n)

end Based

/-- Nonzero columns over the quaternions, with the product topology. -/
def Columns := {z : Fin 3 → ℍ // z ≠ 0}

instance : TopologicalSpace Columns := inferInstanceAs (TopologicalSpace {z : Fin 3 → ℍ // z ≠ 0})

def rightLine (x y : Columns) : Prop :=
  ∃ q : ℍ, q ≠ 0 ∧ ∀ i, y.val i = x.val i * q

def HP2 : Based where
  carrier := Quot rightLine
  pt := Quot.mk _ (⟨fun i => if i = 0 then 1 else 0, by
    intro h
    have := congrFun h 0
    simp at this⟩ : Columns)

/-- The reduced mapping cone of the fourth power on the unit circle.
The cone is attached at parameter 0 and collapsed at parameter 1. -/
inductive ConeRel : (Circle ⊕ I × Circle) → (Circle ⊕ I × Circle) → Prop
  | attach (z : Circle) : ConeRel (.inr (0,z)) (.inl (z ^ 4))
  | tip (z : Circle) : ConeRel (.inr (1,z)) (.inl 1)
  | base (s : I) : ConeRel (.inr (s,1)) (.inl 1)

def Moore2 : Based := ⟨Quot ConeRel, Quot.mk _ (.inl 1)⟩
def S1 : Based := ⟨Circle,1⟩
def bottom : Based.Map S1 Moore2 :=
  ⟨⟨fun z => Quot.mk ConeRel (.inl z), continuous_quot_mk.comp continuous_inl⟩, rfl⟩

/-- Place all 19 suspension coordinates outside the smash product.
This is the model Σ¹⁷(P²(4) ∧ HP²) for Z. -/
def Z := (Moore2.smash HP2).susp 17
def Y := Z.sus
def X := Y.sus
def SigmaA := (S1.smash HP2).susp 19
def inclusion : Based.Map SigmaA X := Based.suspMap (Based.smashRight bottom HP2) 19

theorem Z_pathConnected : PathConnectedSpace Z.carrier :=
  Based.sus_pathConnected ((Moore2.smash HP2).susp 16)

abbrev Pi102 := HomotopyGroup.Pi 102 X.carrier X.pt

/-- Multiplication on Mathlib's higher homotopy groups is written multiplicatively. -/
def WitnessGoal : Prop := ∃ x : Pi102, x ^ 8 ≠ 1

end Barratt
