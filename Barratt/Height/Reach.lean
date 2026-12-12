import Barratt.Height.Slab
import Mathlib.Topology.Subpath
import Mathlib.Topology.ContinuousMap.Compact

/-! A view gives a continuous path from the constant map to the
prepared suspension map. Its middle segment reads only a part of
the transition letter. -/
noncomputable section
namespace Barratt.Height

open Reduced LoopFam Set
open scoped unitInterval

variable {A : Based} (c : PointCollar A)

def route (a : (J A).carrier) (y : A.carrier) (p t : I) :=
  (drive c a * atom c y).atTime (t.val*((drive c a).len + p.val*(atom c y).len))

theorem route_cont {T : Type} [TopologicalSpace T] {s : Set T}
    {a : T → (J A).carrier} {y : T → A.carrier} {p t : T → I}
    (ha : ContinuousOn a s) (hy : ContinuousOn y s) (hp : ContinuousOn p s)
    (ht : ContinuousOn t s) :
    ContinuousOn (fun x => route c (a x) (y x) (p x) (t x)) s := by
  let h := (drive_varies c).comp (continuous_fst (Y := A.carrier))
  let k := (atom_varies c).comp (continuous_snd (X := (J A).carrier))
  exact (h.mul k).readOn (ha.prodMk hy) ((continuous_subtype_val.comp_continuousOn ht).mul
    (((drive_varies c).len.comp_continuousOn ha).add ((continuous_subtype_val.comp_continuousOn hp).mul
      ((atom_varies c).len.comp_continuousOn hy))))

theorem route_start (a : (J A).carrier) (y : A.carrier) (p : I) :
    route c a y p 0 = A.sus.pt := (drive c a * atom c y).start _ (by simp)

theorem route_end (a : (J A).carrier) (y : A.carrier) (p : I) :
    route c a y p 1 = A.meridian (p,shave c y) := by
  rw [route,show ((1:I):ℝ) = 1 from rfl,one_mul,
    Run.mul_end _ _ _ (mul_nonneg p.property.1 (atom c y).nonneg),atom_time]

theorem route_low (a : (J A).carrier) (y : A.carrier) (t : I) :
    route c a y 0 t = eval c a t := by
  rw [route,show ((0:I):ℝ) = 0 from rfl,zero_mul,add_zero,eval_time]
  exact Run.mul_left _ _ _ (mul_le_of_le_one_left (drive c a).nonneg t.property.2)

theorem route_high (a : (J A).carrier) (y : A.carrier) (t : I) :
    route c a y 1 t = eval c (a * single A y) t := by
  rw [route,show ((1:I):ℝ) = 1 from rfl,one_mul,eval_time,map_mul,drive_single,Run.mul_len]

namespace View
variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S]
    {c : PointCollar A} {f : C(T,A.sus.carrier)} (v : View c f)

def trace (t : I) (x : T) : A.sus.carrier :=
  if height c f x ≤ 1/4 then eval c (v.a x) t
  else if height c f x ≤ 1/2 then
    route c (v.a x) (key c f x) (progress (level c (f x))) t else eval c (v.b x) t

theorem trace_start (x : T) : v.trace 0 x = A.sus.pt := by
  unfold trace
  split
  · exact Path.source _
  split
  · exact route_start _ _ _ _
  · exact Path.source _

theorem trace_end (x : T) : v.trace 1 x = collapse c (f x) := by
  unfold trace
  split
  · exact (Path.target _).trans (collapse_low c ‹_›).symm
  split
  · exact (route_end _ _ _ _).trans (collapse_eval c _).symm
  · exact (Path.target _).trans (collapse_high c (le_of_not_ge ‹_›)).symm

theorem trace_eq (w : View c f) (x : T) (t : I)
    (a : height c f x ≤ 1/2 → v.a x = w.a x)
    (b : 1/2 ≤ height c f x → v.b x = w.b x) : v.trace t x = w.trace t x := by
  unfold trace
  split
  · rw [a (by linarith)]
  split
  · rw [a ‹_›]
  · rw [b (by linarith)]

theorem eval_on {a : S → (J A).carrier} {t : S → I} {s : Set S} (ha : ContinuousOn a s)
    (ht : ContinuousOn t s) : ContinuousOn (fun x => eval c (a x) (t x)) s :=
  (drive_varies c).readOn ha ((continuous_subtype_val.comp_continuousOn ht).mul ((drive_varies c).len.comp_continuousOn ha))

variable [CompactSpace A.carrier] [T2Space A.carrier]

theorem trace_cont : Continuous (fun z : I × T => v.trace z.1 z.2) := by
  let q : C(I × T,ℝ) := ⟨fun z => height c f z.2,by fun_prop⟩
  have E (z : I × T) : q z = height c f z.2 := rfl
  have L (s : Set (I × T)) (h : ∀ z ∈ s, q z ≤ 1/2) :
      ContinuousOn (fun z => v.a z.2) s :=
    v.ha.comp continuous_snd.continuousOn (fun z hz => h z hz)
  rw [← continuousOn_univ]
  unfold trace
  refine piece isClosed_univ q (1/4) ?_ ?_ ?_
  · exact eval_on (L _ (fun z hz => le_trans hz.2 (by norm_num : (1:ℝ)/4 ≤ 1/2)))
      continuous_fst.continuousOn
  · refine piece (isClosed_univ.inter (isClosed_le continuous_const q.continuous)) q (1/2) ?_ ?_ ?_
    · apply route_cont c (L _ (fun _ hz => hz.2)) _ (Continuous.continuousOn (by fun_prop))
        continuous_fst.continuousOn
      apply key_cont c f continuous_snd.continuousOn
      exact fun _ hz => ⟨lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) hz.1.2,
        lt_of_le_of_lt hz.2 (by norm_num : (1:ℝ)/2 < 1)⟩
    · exact eval_on (v.hb.comp continuous_snd.continuousOn (fun _ hz => hz.2))
        continuous_fst.continuousOn
    · intro z _ hz
      rw [E] at hz
      rw [progress_one (le_of_eq hz.symm),route_high,v.meet _ hz]
  · intro z _ hz
    rw [E] at hz
    rw [if_pos (show height c f z.2 ≤ 1/2 by linarith),progress_zero (le_of_eq hz),route_low]

end View

end Barratt.Height

end

/-! Compact-open control of the height gives a finite subdivision of a
loop of maps into segments to which the chart transport applies. -/
noncomputable section
namespace Barratt.Height

open LoopFam Set unitInterval
open scoped unitInterval

variable {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    {A : Based} (c : PointCollar A) (f : LoopFam T A.sus)

def slabMap (t u : I) := ((track f).subpath t u).toContinuousMap.uncurry

theorem slabMap_first (t u : I) (x : T) : slabMap f t u (0,x) = track f t x :=
  DFunLike.congr_fun ((track f).subpath t u).source x

theorem slabMap_last (t u : I) : (slabMap f t u).curry 1 = track f u :=
  ((track f).subpath t u).target

theorem partition (P : I → Prop) (h : P 0)
    (step : ∀ t u, Small c (track f t) (slabMap f t u) → P t → P u) : P 1 := by
  let H : C(I,C(T,ℝ)) := (height c (track f).toContinuousMap.uncurry).curry
  let U (t : I) := {u | dist (H u) (H t) < 1/40}
  have o (t : I) : IsOpen (U t) :=
    isOpen_lt (H.continuous.dist continuous_const) continuous_const
  have p : Set.univ ⊆ ⋃ t, U t := fun t _ => Set.mem_iUnion.mpr ⟨t,by
    change dist (H t) (H t) < 1/40; norm_num⟩
  obtain ⟨r,hr,mono,⟨n,hn⟩,sub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval o p
  have loop (j : ℕ) : P (r j) := by
    induction j with
    | zero => rwa [hr]
    | succ j ih =>
      apply step _ _ _ ih
      refine ⟨slabMap_first _ _ _,?_⟩
      intro t x
      obtain ⟨a,ha⟩ := sub j
      have le := mono (Nat.le_succ j)
      let u := Set.Icc.convexComb (r j) (r (j+1)) t
      have hu : u ∈ Set.Icc (r j) (r (j+1)) := by
        rw [← Set.uIcc_of_le le,← Path.range_subpathAux]
        exact ⟨t,rfl⟩
      have h₀ : dist (H (r j)) (H a) < 1/40 := ha ⟨le_rfl,le⟩
      have h₁ : dist (H u) (H a) < 1/40 := ha hu
      change |H u x - H (r j) x| < 1/20
      rw [← Real.dist_eq]
      apply lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist x)
      exact lt_of_le_of_lt (dist_triangle_right (H u) (H (r j)) (H a)) (by linarith)
  rw [← hn n le_rfl]
  exact loop n

end Barratt.Height

end

/-! Continuation over one segment preserves the full path class,
including both endpoints in the mapping space. -/
noncomputable section
namespace Barratt.Height

open Reduced LoopFam
open scoped unitInterval

variable {A : Based} {T S : Type} [TopologicalSpace T] [TopologicalSpace S]
    {c : PointCollar A} {f : C(T,A.sus.carrier)} {g : C(I × T,A.sus.carrier)}

namespace View

theorem same {k : C(S,A.sus.carrier)} (v : View c f) (w : View c k) (t : I) (x : T) (y : S)
    (e : f x = k y)
    (a : height c f x ≤ 1/2 → v.a x = w.a y)
    (b : 1/2 ≤ height c f x → v.b x = w.b y) :
    v.trace t x = w.trace t y := by
  have E : height c k y = height c f x := congrArg (fun z => (level c z).val) e.symm
  unfold trace key
  rw [E,← e]
  split
  · rw [a (by linarith)]
  split
  · rw [a ‹_›]
  · rw [b (by linarith)]

variable [CompactSpace A.carrier] [T2Space A.carrier]

def path (v : View c f) : Path (ContinuousMap.const T A.sus.pt) ((collapse c).comp f) where
  toFun := (show C(I × T,A.sus.carrier) from ⟨_,v.trace_cont⟩).curry
  source' := ContinuousMap.ext v.trace_start
  target' := ContinuousMap.ext v.trace_end

def square (u : View c g) : C(I × I,C(T,A.sus.carrier)) :=
  (show C((I × I) × T,A.sus.carrier) from
    ⟨fun z => u.trace z.1.1 (z.1.2,z.2),
      u.trace_cont.comp (show Continuous (fun z : (I × I) × T => (z.1.1,z.1.2,z.2))
        by fun_prop)⟩).curry

theorem square_at (u : View c g) (r t : I) (x : T) :
    u.square (r,t) x = u.trace r (t,x) := rfl

end View

namespace Sheet
variable [LocallyCompactSpace T] [CompactSpace A.carrier] [T2Space A.carrier]
    (s : Sheet c f) (C : Coherence A)

def shifted : Path (ContinuousMap.const T A.sus.pt) ((collapse c).comp f) where
  toFun r := (s.adjust C).square (r,1)
  continuous_toFun := by fun_prop
  source' := ContinuousMap.ext fun x => (s.adjust C).trace_start (1,x)
  target' := ContinuousMap.ext fun x => (s.adjust C).trace_end (1,x)

theorem adjust_path : s.view.path.Homotopic (s.shifted C) := by
  refine ⟨{ toFun := fun p => (s.adjust C).square (p.2,p.1)
            continuous_toFun := by fun_prop
            map_zero_left := ?_
            map_one_left := fun _ => rfl
            prop' := ?_ }⟩
  · intro t
    apply ContinuousMap.ext
    intro x
    exact (s.adjust C).same s.view t (0,x) x rfl (fun _ => rfl)
      (fun h => s.change_start C x h)
  · rintro u t (rfl|rfl)
    · exact ContinuousMap.ext fun x =>
        ((s.adjust C).trace_start (u,x)).trans (s.view.trace_start x).symm
    · exact ContinuousMap.ext fun x =>
        ((s.adjust C).trace_end (u,x)).trans (s.view.trace_end x).symm

theorem slab_left (d : Small c f g) (t : I) :
    (s.slab C d).view.square (t,0) = s.shifted C t := by
  apply ContinuousMap.ext
  intro x
  have he : height c g (0,x) = height c f x := congrArg (fun z => (level c z).val) (d.start x)
  exact (s.slab C d).view.same (s.adjust C) t (0,x) (1,x) (d.start x)
    (fun h => s.extend_old C (he ▸ h)) (fun h => s.advance_start C d x (he ▸ h))

include C in
theorem transport {k : C(T,A.sus.carrier)} (d : Small c f g)
    (e : g.curry 1 = k) (p : Path ((collapse c).comp f) ((collapse c).comp k))
    (h : ∀ t x, p t x = collapse c (g (t,x))) :
    ∃ w : Sheet c k, (s.view.path.trans p).Homotopic w.view.path := by
  subst k
  let v := s.slab C d
  refine ⟨v.cut 1,((s.adjust_path C).hcomp (Path.Homotopic.refl p)).trans ?_⟩
  refine elbow _ _ _ v.view.square ?_ ?_ (s.slab_left C d) (fun _ => rfl)
  · intro t
    exact ContinuousMap.ext fun x => v.view.trace_start (t,x)
  · intro t
    exact ContinuousMap.ext fun x => (v.view.trace_end (t,x)).trans (h t x).symm

end Sheet

end Barratt.Height

end

/-! Every compact Hausdorff family of loops in a double suspension
is represented, up to a homotopy of loop families, by a continuous
family of finite words. -/
noncomputable section
namespace Barratt.Height

open LoopFam Reduced
open scoped unitInterval

variable {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    {A : Based} [CompactSpace A.carrier] [T2Space A.carrier]
    (c : PointCollar A) (f : LoopFam T A.sus)

def initial : Sheet c (track f 0) where
  a _ := 1
  b _ := 1
  ha := continuousOn_const
  hb := continuousOn_const
  meet x h _ := by
    change 2/5 ≤ (level c (f x 0)).val at h
    rw [Path.source,level_base] at h
    norm_num at h

def through (t : I) := startPart (track (push (prep c 1) f)) t

def Reached (t : I) : Prop :=
  ∃ s : Sheet c (track f t), (through c f t).Homotopic s.view.path

omit [CompactSpace T] [T2Space T] in
theorem reached_zero : Reached c f 0 := by
  refine ⟨initial c f,?_⟩
  suffices through c f 0 = (initial c f).view.path by rw [this]
  apply Path.ext
  funext t
  apply ContinuousMap.ext
  intro x
  change startPart (track (push (prep c 1) f)) 0 t x = (initial c f).view.trace t x
  rw [startPart_zero]
  have e : height c (track f 0) x = 0 := by
    change (level c (f x 0)).val = 0
    rw [Path.source,level_base]; rfl
  rw [View.trace,e,if_pos (by norm_num : (0:ℝ) ≤ 1/4)]
  change A.sus.pt = eval c 1 t
  rw [eval_one]; rfl

variable (C : Coherence A)

include C in
theorem reached_step (t u : I) (d : Small c (track f t) (slabMap f t u))
    (h : Reached c f t) : Reached c f u := by
  obtain ⟨s,hs⟩ := h
  let γ := track (push (prep c 1) f)
  obtain ⟨w,hw⟩ := s.transport C d (slabMap_last f t u) (γ.subpath t u) (fun _ _ => rfl)
  exact ⟨w,(startPart_trans γ t u).symm.trans
    ((hs.hcomp (Path.Homotopic.refl _)).trans hw)⟩

include C in
theorem onto_eval :
    ∃ a : C(T,(J A).carrier), cls f = cls ((eval c).comp a) := by
  obtain ⟨s,hs⟩ := partition c f (Reached c f) (reached_zero c f) (reached_step c f C)
  have he (x : T) : height c (track f 1) x = 0 := by
    change (level c (f x 1)).val = 0
    rw [Path.target,level_base]; rfl
  let a : C(T,(J A).carrier) := ⟨s.a,continuousOn_univ.mp
    (s.ha.mono (fun x _ => show height c (track f 1) x ≤ 3/5 by rw [he]; norm_num))⟩
  refine ⟨a,(prep_cls c f).trans ?_⟩
  unfold cls
  apply congrArg MulOpposite.op
  apply congrArg FundamentalGroup.fromPath
  rw [Path.Homotopic.Quotient.eq]
  obtain ⟨H⟩ := hs
  have E (t : I) : s.view.path t = track ((eval c).comp a) t := by
    apply ContinuousMap.ext
    intro x
    change s.view.trace t x = eval c (a x) t
    rw [View.trace,he,if_pos (by norm_num : (0:ℝ) ≤ 1/4)]
    rfl
  refine ⟨{ toContinuousMap := H.toContinuousMap
            map_zero_left := fun t => (H.apply_zero t).trans (startPart_one _ _)
            map_one_left := fun t => (H.apply_one t).trans (E t)
            prop' := ?_ }⟩
  rintro t x (rfl|rfl)
  · exact (H.source t).trans (track (push (prep c 1) f)).source.symm
  · exact H.target t

theorem onto_suspension (B : Based) [CompactSpace B.sus.carrier] [T2Space B.sus.carrier]
    (d : PointCollar B.sus) (p : LoopFam T B.sus.sus) :
    ∃ a : C(T,(J B.sus).carrier), cls p = cls ((eval d).comp a) :=
  onto_eval d p (coherent B)

end Barratt.Height

end
