import Barratt.Loops.Samelson

/-! The sphere in the paper, constructed with ordinary paths and the
meridians of the reduced suspension. Only the choice of a nullhomotopy
of the fourfold multiple is left free. -/
noncomputable section
namespace Barratt.Actual
open Slot Samelson FourFaces LoopFam LoopSamelson Sphere
open scoped unitInterval
attribute [local instance] A_compact A_t2 Y_compact Y_t2

def meridians (D : Based) : D.Map (loops D.sus) where
  f := ⟨fun x => (show Path D.sus.pt D.sus.pt from
    { toFun := fun t => D.meridian (t,x)
      continuous_toFun := by fun_prop
      source' := D.meridian_base _ _ (.inl rfl)
      target' := D.meridian_base _ _ (.inr (.inl rfl)) }),by
    apply Path.continuous_uncurry_iff.mp
    change Continuous fun p : D.carrier × I => D.meridian (p.2,p.1)
    fun_prop⟩
  base := by
    apply Path.ext
    exact funext fun t => D.meridian_base _ _ (.inr (.inr rfl))

theorem t2 : T2Space SigmaA.carrier := A.sus_t2

def u : A.Map (loops SigmaA) := meridians A
def v : Y.Map (loops X) := meridians Y
def incLetter : A.Map (loops X) := Based.thenMap u (loopMap inclusion)

theorem letter_inc (a : A.carrier) : v.f (inc.f a) = incLetter.f a := by
  apply Path.ext
  rfl

def rawBottom := mixedWord u u
def rawMixed := mixedWord v incLetter
def L : Phi.Four.Map (loops SigmaA) := ell u
def L' : Phi.Mixed.Map (loops X) := LoopSamelson.descend Collar.mixed rawMixed

theorem raw_inc : rawMixed.comp FourFaces.insert = push inclusion rawBottom := by
  unfold rawBottom rawMixed mixedWord
  rw [push_left]
  rfl

theorem L_pack (x : P A) : L.f (π₄ A x) = normalize Collar.slot rawBottom x :=
  LoopSamelson.descend_pack _ rawBottom x

theorem mixed_pack (x : P Y) : L'.f (π₄ Y x) = normalize Collar.mixed rawMixed x :=
  LoopSamelson.descend_pack _ rawMixed x

theorem agree (z : Phi.Four.carrier) :
    L'.f (Phi.attach.f z) = (loopMap inclusion).f (L.f z) := by
  obtain ⟨x,rfl⟩ := Balanced.pack_surjective A A A A z
  change L'.f (Phi.attach.f (π₄ A x)) = (loopMap inclusion).f (L.f (π₄ A x))
  rw [attach_pack,mixed_pack,Actual.L_pack]
  have h := normalize_insert rawMixed
  rw [raw_inc,normalize_push] at h
  exact DFunLike.congr_fun h x

def br : Sphere.Bracket := @LoopSamelson.bracket u t2

theorem four : CubeMap.cl (Glue.run L) ^ 4 = 1 := br.four

def construction : Sphere.Construction := Glue.build br L L' rfl agree

def filling : construction.Filling := Classical.choice br.fill

def x : Pi102 := construction.x filling

theorem comparison :
    ((construction.included filling).trans
      (GenLoop.toLoop 0 (construction.sphere filling))).Homotopic construction.mixed :=
  construction.comparison filling

end Barratt.Actual
