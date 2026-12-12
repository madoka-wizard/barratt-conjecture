import Barratt.Samelson.Bracket
import Barratt.Sphere.Glue

/-!
# Input to the realization step

The model only refers to letters, group homomorphisms and a comparison
with loop spaces. In particular no bracket laws, maps on fourfold smash
products, or fillings of the comparison sphere are fields of this record.
No assertion of equivalence or nontriviality is built into this interface.
-/
noncomputable section
namespace Barratt
open Samelson Slot Balanced
open scoped unitInterval

structure GroupModel where
  G : Type
  H : Type
  K : Type
  [gg : Group G]
  [gh : Group H]
  [gk : Group K]
  [tg : TopologicalSpace G]
  [th : TopologicalSpace H]
  [tk : TopologicalSpace K]
  [cg : IsTopologicalGroup G]
  [ch : IsTopologicalGroup H]
  [ck : IsTopologicalGroup K]
  a : In A G
  y : In Y H
  j : G →* H
  p : H →* K
  cj : Continuous j
  cp : Continuous p
  letters : ∀ x, y.f (inc.f x) = j (a.f x)
  kernel : ∀ x, p (j x) = 1
  eA : (point G).Map (loops SigmaA)
  eY : (point H).Map (loops X)
  eQ : (point K).Map (loops Q)
  onA : ∀ x, eY.f (j x) = (loopMap inclusion).f (eA.f x)
  natural : C(I × H, (loops Q).carrier)
  start : ∀ x, natural (0,x) = (loopMap pinch).f (eY.f x)
  finish : ∀ x, natural (1,x) = eQ.f (p x)
  fixed : ∀ s x, natural (s,j x) = (loops Q).pt

attribute [instance] GroupModel.gg GroupModel.gh GroupModel.gk
  GroupModel.tg GroupModel.th GroupModel.tk GroupModel.cg GroupModel.ch GroupModel.ck

namespace GroupModel
attribute [local instance] A_compact A_t2 Y_compact Y_t2
variable (r : GroupModel)

def bottomLetter : In A r.H := Based.thenMap inc r.y

def mixedL : In Phi.Mixed r.H := L r.y r.bottomLetter

def baseMap : Phi.Four.Map (loops SigmaA) := Based.thenMap (L r.a r.a) r.eA

def mixedMap : Phi.Mixed.Map (loops X) := Based.thenMap r.mixedL r.eY

theorem on_letter (x : A.carrier) : r.bottomLetter.f x = r.j (r.a.f x) := r.letters _

private theorem natural_L {G H : Type} [Group G] [Group H] (f : G →* H) (a b c d : G) :
    f (Cohen.L a b c d) = Cohen.L (f a) (f b) (f c) (f d) := by
  simp only [Cohen.L,commutatorElement_def,map_mul,map_inv]

theorem on_bottom (z : Phi.Four.carrier) :
    r.mixedL.f (Phi.attach.f z) = r.j ((L r.a r.a).f z) := by
  obtain ⟨x,rfl⟩ := pack_surjective A A A A z
  change (L r.y r.bottomLetter).f (Phi.attach.f (π₄ A x)) =
    r.j ((L r.a r.a).f (π₄ A x))
  rw [attach_pack,L_pack,L_pack,natural_L,r.letters,r.on_letter,r.on_letter,r.on_letter]

theorem in_kernel (z : Phi.Mixed.carrier) : r.p (r.mixedL.f z) = 1 := by
  obtain ⟨x,rfl⟩ := pack_surjective Y A A A z
  change r.p ((L r.y r.bottomLetter).f (π₄ Y x)) = 1
  rw [L_pack,natural_L,r.on_letter,r.kernel]
  simp [Cohen.L]

theorem on_face (z : Phi.Four.carrier) :
    r.mixedMap.f (Phi.attach.f z) = (loopMap inclusion).f (r.baseMap.f z) := by
  change r.eY.f (r.mixedL.f (Phi.attach.f z)) =
    (loopMap inclusion).f (r.eA.f ((L r.a r.a).f z))
  rw [r.on_bottom,r.onA]

def contract : C(I × Phi.Mixed.carrier,(loops Q).carrier) :=
  ⟨fun p => r.natural (p.1,r.mixedL.f p.2), by fun_prop⟩

theorem contract_start (z : Phi.Mixed.carrier) :
    r.contract (0,z) = (loopMap pinch).f (r.mixedMap.f z) := r.start _

theorem contract_finish (z : Phi.Mixed.carrier) :
    r.contract (1,z) = (loops Q).pt := by
  change r.natural (1,r.mixedL.f z) = _
  rw [r.finish,r.in_kernel]
  exact r.eQ.base

theorem contract_fixed (s : I) (z : Phi.Four.carrier) :
    r.contract (s,Phi.attach.f z) = (loops Q).pt := by
  change r.natural (s,r.mixedL.f (Phi.attach.f z)) = _
  rw [r.on_bottom,r.fixed]

end GroupModel
end Barratt
