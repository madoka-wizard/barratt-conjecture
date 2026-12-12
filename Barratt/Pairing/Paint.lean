import Barratt.Sphere.MeridianLift
import Barratt.Hit.Strips
import Barratt.AS.CellSizes

/-! A two-letter projection defined on a family of ordinary loops.
The current meridian coordinate chooses the second time. -/
noncomputable section
namespace Barratt
open scoped unitInterval

structure Probe (T : Type) [TopologicalSpace T] (A B : Based) where
  now : C(T,I)
  current : C(T,A.sus.carrier)
  later : C(T × I,B.carrier)
  start : ∀ x, later (x,0) = B.pt
  finish : ∀ x, later (x,1) = B.pt
  meet : ∀ x, current x = A.sus.pt ∨ later (x,now x) = B.pt

namespace Probe
variable {T : Type} [TopologicalSpace T] {A B : Based} (d : Probe T A B)

def raw (x : T) (r : I) (y : A.carrier) :=
  if d.now x ≤ r then A.pair B (y,d.later (x,r)) else (A.smash B).pt

theorem raw_zero (x : T) (r : I) (y : A.carrier) (h : A.meridian (r,y) = A.sus.pt) :
    d.raw x r y = (A.smash B).pt := by
  unfold raw
  split
  · rcases (A.meridian_eq_base_iff r y).mp h with rfl|rfl|rfl
    · rw [d.start,A.pair_right]
    · rw [d.finish,A.pair_right]
    · exact A.pair_left _ _
  · rfl

def read (x : T) : (A.smash B).carrier :=
  d.raw x (Meridian.pick A (d.current x)).1 (Meridian.pick A (d.current x)).2

theorem read_zero (x : T) (h : d.current x = A.sus.pt) :
    d.read x = (A.smash B).pt := d.raw_zero _ _ _ ((Meridian.pick_eq _).trans h)

theorem read_eq (x : T) (r : I) (y : A.carrier) (h : d.current x = A.meridian (r,y)) :
    d.read x = d.raw x r y := by
  by_cases e : d.current x = A.sus.pt
  · exact (d.read_zero x e).trans (d.raw_zero _ _ _ (h.symm.trans e)).symm
  · unfold read; rw [Meridian.unique h e]

theorem meet_raw (x : T) (r : I) (y : A.carrier) (h : d.current x = A.meridian (r,y))
    (e : d.now x = r) : A.pair B (y,d.later (x,r)) = (A.smash B).pt := by
  rcases d.meet x with k|k
  · have hh := d.raw_zero x r y (h.symm.trans k)
    rwa [raw,if_pos e.le] at hh
  · rw [← e,k,A.pair_right]

variable [CompactSpace A.carrier] [T2Space A.carrier]

@[fun_prop] theorem continuous_read : Continuous d.read := by
  apply Meridian.continuous d.current
  let G := Meridian.graph (A := A) d.current
  have he (z : G) : d.read z.val.1 = d.raw z.val.1 z.val.2.1 z.val.2.2 :=
    d.read_eq _ _ _ z.property
  simp_rw [he]
  unfold raw
  refine continuous_if_le (by fun_prop) (by fun_prop) ?_
    continuous_const.continuousOn (fun z hz => d.meet_raw _ _ _ z.property hz)
  exact (by fun_prop : Continuous (fun z : G => A.pair B
    (z.val.2.2,d.later (z.val.1,z.val.2.1)))).continuousOn

def output : C(T,(A.smash B).carrier) := ⟨d.read,d.continuous_read⟩

end Probe
end Barratt

end

/-! Rotating the meridian and the free test parameter converts the
suspended projection to the two-time cut. Every intermediate map is
zero when the current letter is zero. -/
noncomputable section
namespace Barratt.Probe
open scoped unitInterval
open AS

variable {T : Type} [TopologicalSpace T] {A B : Based} (d : Probe T A B)

def openPair (x : T) (y : A.carrier) (w : I × I) :=
  A.sus.pair B (A.meridian (w.1,y),d.later (x,w.2))

theorem open_zero (x : T) (y : A.carrier) (w : I × I)
    (h : w.1 = 0 ∨ w.1 = 1 ∨ w.2 = 0 ∨ w.2 = 1 ∨ y = A.pt) :
    d.openPair x y w = (A.sus.smash B).pt := by
  apply (A.sus.smash_eq_base_iff B _ _).mpr
  rcases h with h|h|h|h|h
  · exact .inl (A.meridian_base _ _ (.inl h))
  · exact .inl (A.meridian_base _ _ (.inr (.inl h)))
  · exact .inr (by rw [h,d.start])
  · exact .inr (by rw [h,d.finish])
  · exact .inl (A.meridian_base _ _ (.inr (.inr h)))

def plane (s t r : I) := Turn.rotate (s,unitInterval.symm t,r)

def corner (x : T) (s t r : I) (y : A.carrier) :=
  if d.now x ≤ (plane s t r).2 then d.openPair x y (plane s t r) else (A.sus.smash B).pt

theorem open_dead (x : T) (s t r : I) (y : A.carrier)
    (h : t = 0 ∨ t = 1 ∨ A.meridian (r,y) = A.sus.pt) :
    d.openPair x y (plane s t r) = (A.sus.smash B).pt := by
  by_cases e : y = A.pt
  · exact d.open_zero _ _ _ (.inr (.inr (.inr (.inr e))))
  have g : unitInterval.symm t = 0 ∨ unitInterval.symm t = 1 ∨ r = 0 ∨ r = 1 := by
    rcases h with rfl|rfl|h
    · simp
    · simp
    · exact .inr (.inr (((A.meridian_eq_base_iff _ _).mp h).imp_right
        (fun k => k.resolve_right e)))
  apply d.open_zero
  have a := Turn.rotate_boundary s _ _ g
  unfold plane
  exact a.imp_right fun h => h.imp_right fun k => k.imp_right Or.inl

theorem corner_zero (x : T) (s t r : I) (y : A.carrier)
    (h : t = 0 ∨ t = 1 ∨ A.meridian (r,y) = A.sus.pt) :
    d.corner x s t r y = (A.sus.smash B).pt := by
  rw [corner,d.open_dead _ _ _ _ _ h,ite_self]

def turn (s t : I) (x : T) :=
  d.corner x s t (Meridian.pick A (d.current x)).1 (Meridian.pick A (d.current x)).2

theorem turn_zero (s t : I) (x : T) (h : t = 0 ∨ t = 1 ∨ d.current x = A.sus.pt) :
    d.turn s t x = (A.sus.smash B).pt :=
  d.corner_zero _ _ _ _ _ (h.imp_right fun k => k.imp_right fun e => (Meridian.pick_eq _).trans e)

theorem turn_eq (s t : I) (x : T) (r : I) (y : A.carrier)
    (h : d.current x = A.meridian (r,y)) : d.turn s t x = d.corner x s t r y := by
  by_cases e : d.current x = A.sus.pt
  · exact (d.turn_zero _ _ _ (.inr (.inr e))).trans
      (d.corner_zero _ _ _ _ _ (.inr (.inr (h.symm.trans e)))).symm
  · unfold turn; rw [Meridian.unique h e]

theorem turn_end (t : I) (x : T) :
    d.turn 1 t x = if d.now x ≤ t then A.sus.pair B (d.current x,d.later (x,t))
      else (A.sus.smash B).pt := by
  unfold turn corner plane openPair
  rw [Turn.rotate_one,unitInterval.symm_symm,Prod.mk.eta,Meridian.pick_eq]

attribute [local instance] Based.sus_compact Based.sus_t2 Based.smash_compact Based.smash_t2
variable [CompactSpace A.carrier] [T2Space A.carrier] [CompactSpace B.carrier] [T2Space B.carrier]

theorem turn_start (t : I) (x : T) :
    d.turn 0 t x = (Arrange.outer A B).e
      ((A.smash B).meridian (unitInterval.symm t,d.read x)) := by
  obtain ⟨⟨r,y⟩,h⟩ := (sus_collapse A).onto (d.current x)
  rw [d.turn_eq _ _ _ _ _ h.symm,d.read_eq _ _ _ h.symm,corner,plane,Turn.rotate_zero,
    raw]
  split
  · exact (Arrange.outer_apply _ _ _ _ _).symm
  · rw [(A.smash B).meridian_base _ _ (.inr (.inr rfl)),(Arrange.outer A B).base]

end Barratt.Probe

end

/-! Continuity of the rotation across collisions and the collapsed
meridian faces. -/
noncomputable section
namespace Barratt.Probe
open scoped unitInterval

variable {T D : Type} [TopologicalSpace T] [TopologicalSpace D] {A B : Based}
  (d : Probe T A B)

@[fun_prop] theorem continuous_plane {s t r : D → I}
    (hs : Continuous s) (ht : Continuous t) (hr : Continuous r) :
    Continuous (fun x => plane (s x) (t x) (r x)) := by
  unfold plane; fun_prop

theorem meet_turn (s t : I) (x : T) (r : I) (y : A.carrier)
    (h : d.current x = A.meridian (r,y)) (e : d.now x = (plane s t r).2) :
    d.openPair x y (plane s t r) = (A.sus.smash B).pt := by
  rcases d.meet x with f|f
  · exact d.open_dead _ _ _ _ _ (.inr (.inr (h.symm.trans f)))
  · rw [openPair,← e,f,A.sus.pair_right]

variable [CompactSpace A.carrier] [T2Space A.carrier]

@[fun_prop] theorem continuous_turn {s t : D → I} {x : D → T}
    (hs : Continuous s) (ht : Continuous t) (hx : Continuous x) :
    Continuous (fun p => d.turn (s p) (t p) (x p)) := by
  let f : C(D,A.sus.carrier) := ⟨_,d.current.continuous.comp hx⟩
  let G := Meridian.graph (A := A) f
  apply Meridian.continuous f
  have he (z : G) : d.turn (s z.val.1) (t z.val.1) (x z.val.1) =
      d.corner (x z.val.1) (s z.val.1) (t z.val.1) z.val.2.1 z.val.2.2 :=
    d.turn_eq _ _ _ _ _ z.property
  simp_rw [he]
  unfold corner
  have hi : Continuous (fun z : G => plane (s z.val.1) (t z.val.1) z.val.2.1) :=
    continuous_plane (hs.comp (continuous_fst.comp continuous_subtype_val))
      (ht.comp (continuous_fst.comp continuous_subtype_val))
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  refine continuous_if_le (by fun_prop) hi.snd ?_
    continuous_const.continuousOn (fun z hz => d.meet_turn _ _ _ _ _ z.property hz)
  apply Continuous.continuousOn
  exact (A.sus.pair B).continuous.comp
    (A.meridian.continuous.comp (hi.fst.prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))) |>.prodMk
      (d.later.continuous.comp ((hx.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        hi.snd)))

end Barratt.Probe

end

/-! The pair map from the suspension of the Moore source to
Y ∧ Q. Two separate bands enforce the collision condition. -/
noncomputable section
namespace Barratt.Pairing
open AS Based Bands Hit
open scoped unitInterval
attribute [local instance] Y_compact Y_t2 X_compact X_t2 top_compact top_t2
  Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2

abbrev V := Y.smash Q
abbrev Big := X.smash Q

theorem q_compact : CompactSpace Q.carrier := TopA.sus_compact
theorem q_t2 : T2Space Q.carrier := TopA.sus_t2
attribute [local instance] q_compact q_t2

def half (D : Based) (b : Bool) (s : I) : D.sus.Map D.sus where
  f := ⟨fun x => Overlap.move D b x s,by fun_prop⟩
  base := Bands.based D b s

def splitView (b : Bool) : X.Map X := susMap (half Z b 1)
def secondView := thenMap (splitView false) pinch

theorem split_disjoint (x : X.carrier) :
    (splitView true).f x = X.pt ∨ secondView.f x = Q.pt := by
  obtain ⟨⟨t,y⟩,rfl⟩ := (sus_collapse Y).onto x
  rcases Overlap.move_end Z y with a|a
  · exact .inl (Y.meridian_base _ _ (.inr (.inr a)))
  · exact .inr ((congrArg pinch.f (Y.meridian_base t _ (.inr (.inr a)))).trans pinch.base)

variable {P : Based} (f : P.Map (loops X))

def sample : C(I × P.carrier,X.carrier) :=
  ⟨fun x => (f.f x.2 : Loop) x.1,by fun_prop⟩

theorem sample_dead (t : I) (p : P.carrier) (h : t = 0 ∨ t = 1 ∨ p = P.pt) :
    sample f (t,p) = X.pt := by
  change (f.f p : Loop) t = _
  rcases h with rfl|rfl|rfl
  · exact (f.f p : Loop).source
  · exact (f.f p : Loop).target
  · rw [f.base]; rfl

def probe : Probe (I × P.carrier) Y Q where
  now := ContinuousMap.fst
  current := (splitView true).f.comp (sample f)
  later := ⟨fun x => secondView.f (sample f (x.2,x.1.2)),by fun_prop⟩
  start x := (congrArg secondView.f (sample_dead f _ x.2 (.inl rfl))).trans secondView.base
  finish x := (congrArg secondView.f (sample_dead f _ x.2 (.inr (.inl rfl)))).trans secondView.base
  meet x := split_disjoint (sample f x)

theorem probe_dead (t : I) (p : P.carrier) (h : t = 0 ∨ t = 1 ∨ p = P.pt) :
    (probe f).current (t,p) = X.pt :=
  (congrArg (splitView true).f (sample_dead f t p h)).trans (splitView true).base

theorem read_dead (t : I) (p : P.carrier) (h : t = 0 ∨ t = 1 ∨ p = P.pt) :
    (probe f).read (t,p) = V.pt := (probe f).read_zero _ (probe_dead f t p h)

def alpha : P.sus.Map V where
  f := ⟨Quot.lift (probe f).read (fun x y h =>
    (read_dead f x.1 x.2 h.1).trans (read_dead f y.1 y.2 h.2).symm),
    continuous_quot_lift _ (probe f).continuous_read⟩
  base := read_dead _ _ _ (.inl rfl)

theorem alpha_at (t : I) (p : P.carrier) :
    (alpha f).f (P.meridian (t,p)) = (probe f).read (t,p) := rfl

end Barratt.Pairing

end

/-! Separate the two evaluations of the pair map. The two levels
of bisection recover the same four views as the ordered test. -/
noncomputable section
namespace Barratt.Pairing
open AS Based Bands Hit
open scoped unitInterval
attribute [local instance] Y_compact Y_t2 X_compact X_t2 q_compact q_t2 top_compact top_t2
  Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2

open Overlap

def shade (b : Bool) (t : I) : V.Map V :=
  tensorMap (half Z b t) (susMap (half Ztop b t))

def tint (b : Bool) := shade b 1

def dye (b : Bool) : Big.Map Big :=
  tensorMap (susMap (half Z b 1)) (susMap (half Ztop b 1))

theorem half_base (D : Based) (b : Bool) (x : D.sus.carrier) :
    (half D b 0).f x = x := move_start _ _ _

theorem suspended_half {D : Based} [CompactSpace D.sus.carrier] [T2Space D.sus.carrier]
    (b : Bool) : Continuous (fun z : I × D.sus.sus.carrier =>
      (susMap (half D b z.1)).f z.2) := by
  apply Meridian.continuous (A := D.sus) ContinuousMap.snd
  let G := Meridian.graph (A := D.sus) (ContinuousMap.snd : C(I × D.sus.sus.carrier,D.sus.sus.carrier))
  have e (z : G) : (susMap (half D b z.val.1.1)).f z.val.1.2 =
      D.sus.meridian (z.val.2.1,move D b z.val.2.2 z.val.1.1) :=
    congrArg (susMap (half D b z.val.1.1)).f z.property
  simp_rw [e]; fun_prop

theorem shade_cont (b : Bool) : Continuous (fun z : I × V.carrier =>
    (shade b z.1).f z.2) := by
  letI : CompactSpace Ztop.sus.carrier := top_compact
  letI : T2Space Ztop.sus.carrier := top_t2
  have he := (isProperMap_id (X := I)).prodMap (Y.pair Q).continuous.isProperMap
  have a := he.isClosedMap.isQuotientMap he.continuous
    (Function.surjective_id.prodMap (smash_collapse Y Q).onto)
  apply a.continuous_iff.mpr
  change Continuous (fun x : I × (Y.carrier × Q.carrier) =>
    Y.pair Q (move Z b x.2.1 x.1,(susMap (half Ztop b x.1)).f x.2.2))
  exact (Y.pair Q).continuous.comp
    ((by fun_prop : Continuous (fun x : I × (Y.carrier × Q.carrier) => move Z b x.2.1 x.1)).prodMk
      ((suspended_half (D := Ztop) b).comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))

theorem shade_zero (b : Bool) (x : V.carrier) : (shade b 0).f x = x := by
  obtain ⟨⟨y,z⟩,rfl⟩ := (smash_collapse Y Q).onto x
  obtain ⟨⟨t,w⟩,rfl⟩ := (sus_collapse TopA).onto z
  change Y.pair Q ((half Z b 0).f y,TopA.meridian (t,(half Ztop b 0).f w)) = _
  rw [half_base,half_base]

theorem tint_hom (b : Bool) : (ContinuousMap.id _).Homotopic (tint b).f :=
  ⟨{ toFun := fun z => (shade b z.1).f z.2
     continuous_toFun := shade_cont b
     map_zero_left := shade_zero b
     map_one_left := fun _ => rfl }⟩

theorem tint_clash (x : V.carrier) :
    (tint true).f x = V.pt ∨ (tint false).f x = V.pt := by
  obtain ⟨⟨y,z⟩,rfl⟩ := (smash_collapse Y Q).onto x
  rcases move_end Z y with a|a
  · exact .inl ((Y.smash_eq_base_iff Q _ _).mpr (.inl a))
  · exact .inr ((Y.smash_eq_base_iff Q _ _).mpr (.inl a))

theorem through (b : Bool) (t : I) (x : V.carrier) :
    (dye b).f ((Arrange.outer Y Q).e (V.meridian (t,x))) =
      (Arrange.outer Y Q).e (V.meridian (t,(tint b).f x)) := by
  obtain ⟨⟨y,z⟩,rfl⟩ := (smash_collapse Y Q).onto x
  unfold V tint shade
  rw [Arrange.outer_apply,tensor_apply,Arrange.outer_apply]
  rfl

end Barratt.Pairing

end

/-! Rotating two pairs simultaneously, with the two inner colours
kept separate. -/
noncomputable section
namespace Barratt.Pairing
open AS Based Bands Hit
open scoped unitInterval
attribute [local instance] Y_compact Y_t2 X_compact X_t2 q_compact q_t2 top_compact top_t2
  Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2

def primary : Bool → Ix
  | true => 0
  | false => 1

def partner : Bool → Ix
  | true => 2
  | false => 3

theorem view_first (b : Bool) (x : X.carrier) :
    (susMap (half Z b 1)).f ((splitView true).f x) = (view (primary b)).f x := by
  obtain ⟨⟨t,y⟩,rfl⟩ := (sus_collapse Y).onto x
  cases b <;> rfl

theorem view_next (b : Bool) (x : X.carrier) :
    (susMap (half Ztop b 1)).f (secondView.f x) = pinch.f ((view (partner b)).f x) := by
  obtain ⟨⟨t,y⟩,rfl⟩ := (sus_collapse Y).onto x
  change TopA.meridian (t,(half Ztop b 1).f (q.f ((half Z false 1).f y))) =
    TopA.meridian (t,q.f ((slot (partner b)).f y))
  have g : ∀ a z, q.f ((half Z a 1).f z) = (half Ztop a 1).f (q.f z) :=
    fun a z => Bands.natural_move (suspMap (smashRight pinchMoore HP2) 17) a z 1
  rw [← g]
  cases b <;> rfl

variable {P : Based} (f : P.Map (loops X))

def paint (b : Bool) (s u t : I) (p : P.carrier) :=
  (dye b).f ((probe f).turn s u (t,p))

theorem paint_start (b : Bool) (u t : I) (p : P.carrier) :
    paint f b 0 u t p = (Arrange.outer Y Q).e (V.meridian (unitInterval.symm u,
      (tint b).f ((alpha f).f (P.meridian (t,p))))) := by
  rw [paint,Probe.turn_start,through]; rfl

theorem paint_end (b : Bool) (u t : I) (p : P.carrier) :
    paint f b 1 u t p = if t ≤ u then
      X.pair Q ((view (primary b)).f (sample f (t,p)),
        pinch.f ((view (partner b)).f (sample f (u,p)))) else Big.pt := by
  rw [paint,Probe.turn_end]
  by_cases h : t ≤ u
  · rw [if_pos h,if_pos (show (probe f).now (t,p) ≤ u from h)]
    change X.pair Q
      ((susMap (half Z b 1)).f ((splitView true).f (sample f (t,p))),
     (susMap (half Ztop b 1)).f (secondView.f (sample f (u,p)))) = _
    rw [view_first,view_next]
  · rw [if_neg h,if_neg (show ¬(probe f).now (t,p) ≤ u from h)]
    exact (dye b).base

theorem paint_zero (b : Bool) (s u t : I) (p : P.carrier)
    (h : u = 0 ∨ u = 1 ∨ t = 0 ∨ t = 1 ∨ p = P.pt) :
    paint f b s u t p = Big.pt := by
  rw [paint,Probe.turn_zero _ _ _ _ (h.imp_right fun k =>
    k.imp_right (probe_dead f t p))]
  exact (dye b).base

theorem paint_clash (s u v t : I) (p : P.carrier) :
    paint f true s u t p = Big.pt ∨ paint f false s v t p = Big.pt := by
  obtain ⟨⟨r,y⟩,h⟩ := (sus_collapse Y).onto ((probe f).current (t,p))
  have e (b : Bool) (w : I) (hy : (half Z b 1).f y = Y.pt) : paint f b s w t p = Big.pt := by
    rw [paint,(probe f).turn_eq _ _ _ _ _ h.symm,Probe.corner]
    split
    · simp only [Probe.openPair,dye]
      apply (X.smash_eq_base_iff Q _ _).mpr
      exact .inl (Y.meridian_base _ _ (.inr (.inr hy)))
    · exact (dye b).base
  exact (Overlap.move_end Z y).imp (e true u) (e false v)

end Barratt.Pairing

end
