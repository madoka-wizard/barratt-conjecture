import Barratt.Pairing.Self

/-! Applying the remaining Moore pinch to the pair map
depends only on the already pinched loop. -/
noncomputable section
namespace Barratt.Pairing
open AS Based Bands Hit
open scoped unitInterval
attribute [local instance] Y_compact Y_t2 X_compact X_t2 q_compact q_t2 top_compact top_t2
  Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2


abbrev High := TopA.smash Q
def both : V.Map High := smashRight q Q

def upperView (b : Bool) : Q.Map Q := susMap (half Ztop b 1)
theorem upper_view (b : Bool) (x : X.carrier) :
    pinch.f ((splitView b).f x) = (upperView b).f (pinch.f x) := by
  obtain ⟨⟨t,y⟩,rfl⟩ := (sus_collapse Y).onto x
  exact congrArg (fun z => TopA.meridian (t,z))
    (Bands.natural_move (suspMap (smashRight pinchMoore HP2) 17) b y 1)

theorem upper_disjoint (x : Q.carrier) :
    (upperView true).f x = Q.pt ∨ (upperView false).f x = Q.pt := by
  obtain ⟨⟨t,y⟩,rfl⟩ := (sus_collapse TopA).onto x
  exact (Overlap.move_end Ztop y).imp
    (fun h => TopA.meridian_base _ _ (.inr (.inr h)))
    (fun h => TopA.meridian_base _ _ (.inr (.inr h)))

def highProbe : Probe (I × (loops Q).carrier) TopA Q where
  now := ContinuousMap.fst
  current := ⟨fun z => (upperView true).f ((z.2 : Path Q.pt Q.pt) z.1),by fun_prop⟩
  later := ⟨fun z => (upperView false).f ((z.1.2 : Path Q.pt Q.pt) z.2),by fun_prop⟩
  start x := (congrArg (upperView false).f (x.2 : Path Q.pt Q.pt).source).trans
    (upperView false).base
  finish x := (congrArg (upperView false).f (x.2 : Path Q.pt Q.pt).target).trans
    (upperView false).base
  meet x := upper_disjoint _

theorem high_dead (t : I) (y : (loops Q).carrier)
    (h : t = 0 ∨ t = 1 ∨ y = (loops Q).pt) :
    highProbe.read (t,y) = High.pt := by
  apply highProbe.read_zero
  change (upperView true).f ((y : Path Q.pt Q.pt) t) = Q.pt
  rcases h with rfl|rfl|rfl
  · rw [Path.source,(upperView true).base]
  · rw [Path.target,(upperView true).base]
  · exact (upperView true).base

def onHigh : (loops Q).sus.Map High where
  f := ⟨Quot.lift highProbe.read (fun x y h =>
    (high_dead x.1 x.2 h.1).trans (high_dead y.1 y.2 h.2).symm),
    continuous_quot_lift _ highProbe.continuous_read⟩
  base := high_dead _ _ (.inl rfl)

theorem both_alpha {P : Based} (f : P.Map (loops X)) (t : I) (x : P.carrier) :
    both.f ((alpha f).f (P.meridian (t,x))) =
      onHigh.f ((loops Q).meridian (t,(loopMap pinch).f (f.f x))) := by
  rw [alpha_at]
  obtain ⟨⟨r,y⟩,h⟩ := (sus_collapse Y).onto ((probe f).current (t,x))
  have g : highProbe.current (t,(loopMap pinch).f (f.f x)) =
      TopA.meridian (r,q.f y) :=
    (upper_view true (sample f (t,x))).symm.trans (congrArg pinch.f h.symm)
  change both.f ((probe f).read (t,x)) = highProbe.read (t,(loopMap pinch).f (f.f x))
  rw [(probe f).read_eq _ _ _ h.symm,highProbe.read_eq _ _ _ g,Probe.raw,Probe.raw]
  change both.f (if t ≤ r then Y.pair Q (y,secondView.f (sample f (r,x))) else V.pt) =
    if t ≤ r then TopA.pair Q (q.f y,(upperView false).f (pinch.f (sample f (r,x)))) else High.pt
  split
  · rw [← upper_view]; rfl
  · exact both.base

end Barratt.Pairing

end

/-! No component of the attaching map on the lower sphere
survives the two Moore pinches. -/
noncomputable section
namespace Barratt.Pairing
open AS Based Bands Hit
open scoped unitInterval
attribute [local instance] Y_compact Y_t2 X_compact X_t2 q_compact q_t2 top_compact top_t2
  Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2


open Sphere CubeMap

theorem suspended_null {N : Type} [Nonempty N] [DecidableEq N] {D : Based}
    (g : Rep N D) (h : cl g = 1) :
    ((susMap (descend g)).f).Homotopic (ContinuousMap.const _ D.sus.pt) := by
  obtain ⟨p⟩ := (null_iff g).mp h
  let L : C((N → I) × I,D.carrier) := ⟨fun z => p z.2 z.1,by fun_prop⟩
  let A : C((sphere N).carrier,C(I,D.carrier)) :=
    ⟨Quot.lift L.curry (fun x y e => ContinuousMap.ext fun t =>
      ((p t).property x e.1).trans ((p t).property y e.2).symm),
      continuous_quot_lift _ L.curry.continuous⟩
  have ha (x : (sphere N).carrier) (s : I) : A x s = (descend (p s)).f x :=
    Quot.inductionOn x fun _ => rfl
  let G : C((I × (sphere N).carrier) × I,D.sus.carrier) :=
    ⟨fun z => D.meridian (z.1.1,A z.1.2 z.2),by fun_prop⟩
  have dead (t : I) (x : (sphere N).carrier) (s : I)
      (e : t = 0 ∨ t = 1 ∨ x = (sphere N).pt) : G.curry (t,x) s = D.sus.pt := by
    change D.meridian (t,A x s) = _
    rw [ha]
    exact D.meridian_base _ _ (e.imp_right (fun k => k.imp_right
      (fun h => (congrArg (descend (p s)).f h).trans (descend (p s)).base)))
  let B : C((sphere N).sus.carrier,C(I,D.sus.carrier)) :=
    ⟨Quot.lift G.curry (fun x y e => ContinuousMap.ext fun t =>
      (dead _ _ t e.1).trans (dead _ _ t e.2).symm),continuous_quot_lift _ G.curry.continuous⟩
  refine ⟨{ toFun := fun z => B z.2 z.1, continuous_toFun := by fun_prop
            map_zero_left := ?_,map_one_left := ?_ }⟩
  · intro x
    obtain ⟨⟨t,z⟩,rfl⟩ := (sus_collapse _).onto x
    change D.meridian (t,A z 0) = D.meridian (t,(descend g).f z)
    rw [ha,p.source]
  · intro x
    obtain ⟨⟨t,z⟩,rfl⟩ := (sus_collapse _).onto x
    change D.meridian (t,A z 1) = D.sus.pt
    rw [ha,p.target]
    refine D.meridian_base _ _ (.inr (.inr ?_))
    exact Quot.inductionOn z fun _ => rfl

variable {k : ℕ} (f : Hit.Extension k)
def lowerSphere : (sphere I101).sus.Map (Moore k).sus := susMap (CubeMap.lower dir k)
def upperPair := thenMap (alpha f.map) both

theorem lower_pinched :
    cl (post (loopMap pinch) (Hit.restrict f.map)) = 1 := by
  rw [← induced_cl,f.lower,adjoint_natural]
  change adjointHom Q (pinchStar Actual.x⁻¹) = 1
  rw [map_inv,Actual.projected,inv_one,map_one]

theorem projected :
    ((upperPair f).f.comp (lowerSphere (k := k)).f).Homotopic (ContinuousMap.const _ High.pt) := by
  let g := post (loopMap pinch) (Hit.restrict f.map)
  have e : (upperPair f).f.comp (lowerSphere (k := k)).f =
      onHigh.f.comp (susMap (descend g)).f := by
    apply ContinuousMap.ext
    intro x
    obtain ⟨⟨t,z⟩,rfl⟩ := (sus_collapse _).onto x
    obtain ⟨y,rfl⟩ := (universal_good I101).1 z
    exact both_alpha f.map t ((CubeMap.lower dir k).f (universal y))
  rw [e]
  have h := (ContinuousMap.Homotopic.refl onHigh.f).comp (suspended_null g (lower_pinched f))
  have eq : onHigh.f.comp (ContinuousMap.const (sphere I101).sus.carrier (loops Q).sus.pt) =
      ContinuousMap.const _ High.pt := ContinuousMap.ext (fun _ => onHigh.base)
  rwa [eq] at h

end Barratt.Pairing

end
