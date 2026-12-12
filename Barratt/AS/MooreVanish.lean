import Barratt.AS.Arrange

/-! The quotient from the ordinary to the reduced Moore cone collapses
exactly its base arc. This also supplies Hausdorffness for the latter. -/
noncomputable section
namespace Barratt.AS.Cone
open CubeMap Function
open scoped unitInterval
attribute [local instance] compact t2 sphere_compact cube_t2

variable {N : Type} [Nonempty N] [DecidableEq N] (i : N) (k : ℕ)

abbrev segment : Based := ⟨I,0⟩
def arc : segment.Map (Over i k) where
  f := ⟨fun s => top (Rel (degreeMap i k)) (s,(sphere N).pt),
    (top _).continuous.comp (continuous_id.prodMk continuous_const)⟩
  base := (top_start _ _).trans (congrArg (floor i k).f (degreeMap i k).base)

theorem arc_zero (s : I) : (squeeze i k).f ((arc i k).f s) = (moore i k).pt :=
  Quot.sound (.side s (fun _ => 0) ⟨i,.inl rfl⟩)

abbrev contracted := (Over i k).collapse (Set.range (arc i k).f)
def crush : (Over i k).Map (contracted i k) := ⟨⟨Quot.mk _,continuous_quot_mk⟩,rfl⟩

theorem crush_arc (s : I) : (crush i k).f ((arc i k).f s) = (contracted i k).pt :=
  Quot.sound ⟨⟨s,rfl⟩,⟨0,(arc i k).base⟩⟩

def expand : (moore i k).Map (contracted i k) := by
  let f := (crush i k).f.comp (floor i k).f
  let g : C(I × (N → I),(contracted i k).carrier) :=
    ⟨fun z => (crush i k).f (top (Rel (degreeMap i k)) (z.1,universal z.2)),by fun_prop⟩
  refine ⟨⟨Quot.lift (Sum.elim f g) ?_,continuous_quot_lift _
    (f.continuous.sumElim g.continuous)⟩,rfl⟩
  intro x y he
  cases he with
  | attach z => exact congrArg (crush i k).f (top_start (degreeMap i k) (universal z))
  | tip z =>
    exact (congrArg (crush i k).f (top_end (degreeMap i k) (universal z))).trans
      (crush_arc i k 1)
  | side s z hz =>
    exact (congrArg (fun w => (crush i k).f (top (Rel (degreeMap i k)) (s,w)))
      (universal.property z hz)).trans (crush_arc i k s)

theorem squeeze_surj : Surjective (squeeze i k).f := by
  intro x
  refine Quot.inductionOn x ?_
  rintro (z|⟨s,z⟩)
  · exact ⟨(floor i k).f z,rfl⟩
  · exact ⟨top (Rel (degreeMap i k)) (s,universal z),rfl⟩

theorem expand_squeeze (x : (Over i k).carrier) :
    (expand i k).f ((squeeze i k).f x) = (crush i k).f x := by
  refine Quot.inductionOn x ?_
  rintro (z|⟨s,z⟩)
  · rfl
  · exact Quot.inductionOn z fun _ => rfl

theorem arc_pair : Pair (arc i k) (squeeze i k) where
  inj := fun _ _ h => congrArg (height (data (degreeMap i k))) h
  proj := ⟨squeeze_surj i k,by
    intro x y h
    have e := congrArg (expand i k).f h
    rw [expand_squeeze,expand_squeeze] at e
    by_cases g : x ∈ Set.range (arc i k).f
    · obtain ⟨s,rfl⟩ := g
      exact .inl (arc_zero i k s)
    · exact .inr (Chart.collapse_inj _ _ _ e g)⟩
  fiber x := by
    refine ⟨fun h => ?_,by rintro ⟨s,rfl⟩; exact arc_zero i k s⟩
    have e := congrArg (expand i k).f h
    rw [expand_squeeze,(expand i k).base] at e
    by_contra g
    have f : x = (Over i k).pt := Chart.collapse_inj (Set.range (arc i k).f) _ _ e g
    exact g ⟨segment.pt,(arc i k).base.trans f.symm⟩

theorem expand_inj : Injective (expand i k).f := by
  intro x y h
  obtain ⟨x,rfl⟩ := squeeze_surj i k x
  obtain ⟨y,rfl⟩ := squeeze_surj i k y
  rw [expand_squeeze,expand_squeeze] at h
  by_cases g : x ∈ Set.range (arc i k).f
  · by_cases e : y ∈ Set.range (arc i k).f
    · obtain ⟨s,rfl⟩ := g
      obtain ⟨t,rfl⟩ := e
      exact (arc_zero i k s).trans (arc_zero i k t).symm
    · exact congrArg _ (Chart.collapse_inj _ _ _ h.symm e).symm
  · exact congrArg _ (Chart.collapse_inj _ _ _ h g)

theorem moore_compact : CompactSpace (moore i k).carrier :=
  Quot.compactSpace (r := CubeMap.Rel i k)

theorem moore_t2 [Finite N] : T2Space (moore i k).carrier := by
  letI : T2Space (contracted i k).carrier :=
    collapse_t2 (Set.range (arc i k).f) (isCompact_range (arc i k).f.continuous).isClosed
  exact T2Space.of_injective_continuous (expand_inj i k) (expand i k).f.continuous

end Barratt.AS.Cone

end

/-! A collar on each of the reduced Moore domains. First deform to
the lower sphere, then use its collar. -/
noncomputable section
namespace Barratt.AS.Cone
open CubeMap Function
open scoped unitInterval
attribute [local instance] compact t2 sphere_compact cube_t2

variable {N : Type} [Nonempty N] [DecidableEq N] (i : N) (k : ℕ)

open Collar Topology
attribute [local instance] moore_t2 moore_compact

theorem lower_inj : Injective (CubeMap.lower i k).f := by
  intro x y he
  have g : (squeeze i k).f ((floor i k).f x) = (squeeze i k).f ((floor i k).f y) := he
  have e (x : (sphere N).carrier) (h : (squeeze i k).f ((floor i k).f x) = (moore i k).pt) :
      x = (sphere N).pt := by
    obtain ⟨s,hs⟩ := ((arc_pair i k).fiber _).mp h
    have eq : s = 0 := congrArg (height (data (degreeMap i k))) hs
    subst s
    exact congrArg (retract (data (degreeMap i k))) (hs.symm.trans (arc i k).base)
  rcases (arc_pair i k).proj.off _ _ g with h|h
  · exact (e x h).trans (e y (g.symm.trans h)).symm
  · exact congrArg (retract (data (degreeMap i k))) h

def cubeCollar (N : Type) [Nonempty N] [Fintype N] : PointCollar (sphere N) :=
  Collar.sphere universal (universal_good N)

theorem panel_zero (x : (sphere N).carrier) :
    panel i k (0,x) = (CubeMap.lower i k).f ((degreeMap i k).f x) :=
  Quot.inductionOn x fun z => Quot.sound (.attach z)

theorem panel_one (x : (sphere N).carrier) : panel i k (1,x) = (moore i k).pt :=
  Quot.inductionOn x fun z => Quot.sound (.tip z)

theorem panel_base (t : I) : panel i k (t,(sphere N).pt) = (moore i k).pt :=
  arc_zero i k t

variable [Fintype N]

def faceCut : C(I × (N → I),I) :=
  ⟨fun p => intervalCut p.1 * (cubeCollar N).cut (universal p.2),by fun_prop⟩

def faceMove : C((I × (N → I)) × I,(moore i k).carrier) :=
  ⟨fun z => panel i k (Collar.expand (z.1.1,z.2),
    (cubeCollar N).move (universal z.1.2,z.2 * grow z.1.1)),by fun_prop⟩

theorem face_final (t : I) (z : N → I) (h : faceCut (t,z) ≠ 1) :
    faceMove i k ((t,z),1) ∈ Set.range (CubeMap.lower i k).f := by
  let c := cubeCollar N
  let b := CubeMap.lower i k
  change intervalCut t * c.cut (universal z) ≠ 1 at h
  change panel i k (Collar.expand (t,1),c.move (universal z,1 * grow t)) ∈ Set.range b.f
  rw [one_mul]
  by_cases lo : (t:ℝ) ≤ 1/4
  · rw [expand_left_end _ lo,panel_zero]; exact ⟨_,rfl⟩
  by_cases hi : 3/4 ≤ (t:ℝ)
  · rw [expand_right_end _ hi,panel_one]; exact ⟨_,b.base⟩
  have hw : intervalCut t = 1 := by
    apply Set.projIcc_of_right_le zero_le_one
    rcases le_total (t:ℝ) (1-t) with hh|hh
    · rw [min_eq_left hh]; linarith
    · rw [min_eq_right hh]; linarith
  rw [hw,one_mul] at h
  rw [grow_one _ (le_of_not_ge lo),c.final _ h,panel_base]
  exact ⟨_,b.base⟩


set_option maxHeartbeats 300000 in
def floorCollar : Collar (moore i k).carrier (Set.range (CubeMap.lower i k).f) := by
  let c := cubeCollar N
  let b := CubeMap.lower i k
  let f : C((sphere N).carrier × I,(moore i k).carrier) :=
    ⟨fun z => b.f z.1,by fun_prop⟩
  let g := Sum.elim f.curry (faceMove i k).curry
  let d := Sum.elim (fun _ : (sphere N).carrier => (0:I)) (faceCut (N := N))
  have hg (x y) (h : CubeMap.Rel i k x y) : g x = g y := by
    apply ContinuousMap.ext
    intro s
    cases h with
    | attach z =>
      change panel i k (Collar.expand (0,s),c.move (universal z,s * grow 0)) = _
      rw [expand_left,grow_zero,mul_zero,c.start,panel_zero]
      rfl
    | tip z =>
      change panel i k (Collar.expand (1,s),c.move (universal z,s * grow 1)) = _
      rw [expand_right,panel_one]
      rfl
    | side t z hz =>
      change panel i k (_,c.move (universal z,_)) = _
      rw [show universal z = (sphere N).pt from universal.property z hz,c.fixed _ rfl,panel_base]
      rfl
  have hd (x y) (h : CubeMap.Rel i k x y) : d x = d y := by
    cases h with
    | attach z => change intervalCut 0 * _ = 0; simp [intervalCut]
    | tip z => change intervalCut 1 * _ = 0; simp [intervalCut]
    | side t z hz =>
      change intervalCut t * c.cut (universal z) = 0
      rw [show universal z = (sphere N).pt from universal.property z hz,c.zero _ rfl,mul_zero]
  let L : C((moore i k).carrier,C(I,(moore i k).carrier)) :=
    ⟨Quot.lift g hg,continuous_quot_lift hg
      (f.curry.continuous.sumElim (faceMove i k).curry.continuous)⟩
  refine { cut := ⟨Quot.lift d hd,continuous_quot_lift hd
              (continuous_const.sumElim faceCut.continuous)⟩,
           move := L.uncurry, start := ?_, zero := ?_, fixed := ?_, final := ?_ }
  · intro x
    refine Quot.inductionOn x ?_
    rintro (z|⟨t,z⟩)
    · rfl
    · change panel i k (Collar.expand (t,0),c.move (universal z,0 * grow t)) =
        panel i k (t,universal z)
      rw [expand_zero,zero_mul,c.start]
  · rintro _ ⟨z,rfl⟩; rfl
  · rintro _ ⟨z,rfl⟩ _; rfl
  · intro x
    refine Quot.inductionOn x ?_
    rintro (z|⟨t,z⟩) h
    · exact ⟨z,rfl⟩
    exact face_final i k t z h

def reducedCollar : PointCollar (moore i k) :=
  Collar.extend (CubeMap.lower i k) (floorCollar i k)
    ((CubeMap.lower i k).f.continuous.isClosedEmbedding (lower_inj i k)).isEmbedding
    (cubeCollar N)

end Barratt.AS.Cone

end

/-! No cohomology away from the two dimensions in the reduced
mapping cone of a cube degree map. -/
noncomputable section
namespace Barratt.AS.Cone
open CubeMap Function
open scoped unitInterval
attribute [local instance] compact t2 sphere_compact cube_t2

variable {N : Type} [Nonempty N] [DecidableEq N] (i : N) (k : ℕ)

attribute [local instance] moore_t2 moore_compact
variable {R : Type} [Ring R] {n s : ℕ}

theorem arc_vanish : Vanishes segment.carrier R n := by
  intro u _ hu
  have h : (ContinuousMap.const I (0:I)).Homotopic (ContinuousMap.id I) := by
    refine ⟨{ toFun := fun p => p.1 * p.2
              continuous_toFun := by fun_prop
              map_zero_left := fun _ => zero_mul _
              map_one_left := fun _ => one_mul _ }⟩
  have g : Exact (pull id u) := (hu.homotopy_iff h).mp (hu.constant _)
  rwa [pull_id] at g

omit [DecidableEq N] in
theorem cube_outside [Fintype N] (size : Fintype.card N = s+1) (e : n ≠ s+1) :
    Vanishes (sphere N).carrier R n := by
  rcases lt_or_gt_of_ne e with h|h
  · exact cube_vanish N R _ size (by omega)
  · exact sphere_above size (universal_good N) h

theorem reduced_vanish [Fintype N] (size : Fintype.card N = s+1)
    (e : n+2 ≠ s+1) (g : n+2 ≠ s+2) :
    Vanishes (moore i k).carrier R (n+2) := by
  have hv : Vanishes (Over i k).carrier R (n+2) :=
    vanish _ (cube_outside size e) (cube_outside size (by omega))
  intro u hu hc
  obtain ⟨w,hw,hg,he⟩ := hc.based (moore i k).pt
  let v : Red (moore i k) R (n+2) :=
    ⟨part (n+3) w,part_len _ _,by
      unfold Closed; rw [d_part]; exact Null.part hw _,hg.part _⟩
  have he' : Exact (u-v.co) := by
    obtain ⟨y,hy⟩ := he
    refine ⟨part (n+2) y,?_⟩
    have e' := hy.part (n+3)
    rw [part_sub,part_sub,hu.part,← d_part] at e'
    exact e'
  apply he'.iff_of_sub.mpr
  exact (arc_pair i k).inject v arc_vanish
    (hv _ (v.dim.pull _) (v.closed.pull (squeeze i k).f.continuous))

end Barratt.AS.Cone

end
