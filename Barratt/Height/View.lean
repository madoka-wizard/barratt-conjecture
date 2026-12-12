import Barratt.Height.Left
import Barratt.Sphere.MeridianLift
import Barratt.Height.Elbow

/-! Reflection gives a homotopy inverse to the one-letter family.
At the middle of the contraction the two letters occupy disjoint
halves of a meridian. -/
noncomputable section
namespace Barratt.Height

open Reduced Overlap unitInterval
open scoped unitInterval

variable (A : Based)

private def rev0 : C(I × A.carrier,A.sus.carrier) :=
  ⟨fun z => A.meridian (σ z.1,z.2),by fun_prop⟩

private theorem rev0_base (p : I × A.carrier) (h : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = A.pt) :
    rev0 A p = A.sus.pt := by
  apply A.meridian_base
  rcases h with h|h|h
  · exact .inr (.inl (by rw [h,symm_zero]))
  · exact .inl (by rw [h,symm_one])
  · exact .inr (.inr h)

def flip : C(A.sus.carrier,A.sus.carrier) :=
  ⟨Quot.lift (rev0 A) (fun p q h => (rev0_base A p h.1).trans (rev0_base A q h.2).symm),
    continuous_quot_lift _ (rev0 A).continuous⟩

theorem flip_at (t : I) (x : A.carrier) :
    flip A (A.meridian (t,x)) = A.meridian (σ t,x) := rfl

theorem flip_flip (x : A.sus.carrier) : flip A (flip A x) = x := by
  refine Quot.inductionOn x ?_
  rintro ⟨t,z⟩
  change flip A (flip A (A.meridian (t,z))) = A.meridian (t,z)
  rw [flip_at,flip_at,symm_symm]

def revLetter := (single A.sus).comp (flip A)

def capTime : C(I,I) :=
  ⟨fun t => min (slide true (t,1)) (σ (slide false (t,1))),by fun_prop⟩

@[simp] theorem capTime_zero : capTime 0 = 0 := by
  change min (slide true (0,1)) _ = _
  rw [slide_zero,slide_zero,symm_zero,min_eq_left (show (0:I) ≤ (1:I) from zero_le_one)]

@[simp] theorem capTime_one : capTime 1 = 0 := by
  change min _ (σ (slide false (1,1))) = _
  rw [slide_one,slide_one,symm_one,min_eq_right (show (0:I) ≤ (1:I) from zero_le_one)]

private def cap0 : C((I × A.carrier) × I,A.sus.carrier) :=
  ⟨fun p => A.meridian (p.2 * capTime p.1.1,p.1.2),by fun_prop⟩

private theorem cap0_base (p : I × A.carrier) (h : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = A.pt)
    (s : I) : (cap0 A).curry p s = A.sus.pt := by
  apply A.meridian_base
  rcases h with h|h|h
  · exact .inl (by rw [h,capTime_zero,mul_zero])
  · exact .inl (by rw [h,capTime_one,mul_zero])
  · exact .inr (.inr h)

def cap : C(A.sus.carrier,C(I,A.sus.carrier)) :=
  ⟨Quot.lift (cap0 A).curry (fun p q h => ContinuousMap.ext fun s =>
    (cap0_base A p h.1 s).trans (cap0_base A q h.2 s).symm),
    continuous_quot_lift _ (cap0 A).curry.continuous⟩

theorem cap_start (x : A.sus.carrier) : cap A x 0 = A.sus.pt := by
  refine Quot.inductionOn x ?_
  rintro ⟨t,z⟩
  exact A.meridian_base (0*capTime t) z (.inl (zero_mul _))

theorem cap_end (x : A.sus.carrier) :
    single A.sus (Overlap.move A true x 1) * revLetter A (Overlap.move A false x 1) =
      single A.sus (cap A x 1) := by
  refine Quot.inductionOn x ?_
  rintro ⟨t,z⟩
  change single A.sus (A.meridian (slide true (t,1),z)) *
    single A.sus (A.meridian (σ (slide false (t,1)),z)) =
    single A.sus (A.meridian (1*capTime t,z))
  rw [one_mul]
  rcases separate t with a|a
  · have e : capTime t = σ (slide false (t,1)) := by
      change min (slide true (t,1)) (σ (slide false (t,1))) = _
      rw [a,min_eq_right (show σ (slide false (t,1)) ≤ 1 from
        (σ (slide false (t,1))).property.2)]
    rw [e,A.meridian_base _ _ (.inr (.inl a)),single_pt,one_mul]
  · have e : capTime t = slide true (t,1) := by
      change min _ (σ (slide false (t,1))) = _
      rw [a,symm_zero,min_eq_left (show slide true (t,1) ≤ 1 from (slide true (t,1)).property.2)]
    rw [e,a,symm_zero,A.meridian_base 1 _ (.inr (.inl rfl)),single_pt,mul_one]

variable [LocallyCompactSpace A.sus.carrier]

theorem cancel :
    (combine (single A.sus) (revLetter A)).Homotopic (nil _ _) := by
  let k : Func A.sus.carrier A.sus := ⟨fun z => single A.sus (cap A z 1),by fun_prop⟩
  have H : (combine (single A.sus) (revLetter A)).Homotopic k := by
    refine ⟨{ toFun := fun p => single A.sus (Overlap.move A true p.2 p.1) *
                revLetter A (Overlap.move A false p.2 p.1)
              continuous_toFun := continuous_pointwise _ _ _ (by fun_prop) (by fun_prop)
              map_zero_left := ?_
              map_one_left := cap_end A }⟩
    intro x
    rw [move_start,move_start]
    rfl
  have B : (nil _ _).Homotopic k := by
    refine ⟨{ toFun := fun p => single A.sus (cap A p.2 p.1)
              continuous_toFun := by fun_prop
              map_zero_left := fun x => ?_
              map_one_left := fun _ => rfl }⟩
    rw [cap_start,single_pt]
    rfl
  exact H.trans B.symm

theorem rev_cancel :
    (combine (revLetter A) (single A.sus)).Homotopic (nil _ _) := by
  have e : combine (revLetter A) (single A.sus) =
      (combine (single A.sus) (revLetter A)).comp (flip A) := by
    apply ContinuousMap.ext
    intro x
    change single A.sus (flip A x) * single A.sus x =
      single A.sus (flip A x) * single A.sus (flip A (flip A x))
    rw [flip_flip]
  rw [e]
  exact (cancel A).comp (ContinuousMap.Homotopic.refl (flip A))

end Barratt.Height

end

/-! A height vanishing at the collapsed point of the reduced suspension.
Across its open middle band we have a continuous transition letter. -/
noncomputable section
namespace Barratt.Height

open Set Topology
open scoped unitInterval

variable {A : Based} (c : PointCollar A)

def peak : C(I,I) := ⟨fun t => clip (2 * min t.val (1-t.val)),by fun_prop⟩

@[simp] theorem peak_zero : peak 0 = 0 := by
  apply clip_lo
  norm_num

@[simp] theorem peak_one : peak 1 = 0 := by
  apply clip_lo
  norm_num

theorem peak_mid {t : I} (h : t.val = 1/2) : peak t = 1 := by
  apply clip_hi
  rw [h]; norm_num

theorem peak_early {t : I} (h : t.val ≤ 1/2) : (peak t).val = 2*t.val := by
  have E : 2*t.val ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [t.property.1],by linarith⟩
  change (clip (2 * min t.val (1-t.val))).val = _
  rw [min_eq_left (show t.val ≤ 1-t.val by linarith)]
  exact congrArg Subtype.val (clip_val ⟨_,E⟩)

def level0 : C(I × A.carrier,I) := ⟨fun z => min (peak z.1) (c.cut z.2),by fun_prop⟩

theorem level0_base (p : I × A.carrier) (h : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = A.pt) :
    level0 c p = 0 := by
  change min (peak p.1) (c.cut p.2) = 0
  rcases h with a|a|a
  · rw [a,peak_zero,min_eq_left (show 0 ≤ c.cut p.2 from (c.cut _).property.1)]
  · rw [a,peak_one,min_eq_left (show 0 ≤ c.cut p.2 from (c.cut _).property.1)]
  · rw [c.zero _ a,min_eq_right (show 0 ≤ peak p.1 from (peak _).property.1)]

def level : C(A.sus.carrier,I) :=
  ⟨Quot.lift (level0 c) (fun p q h => (level0_base c p h.1).trans (level0_base c q h.2).symm),
   continuous_quot_lift _ (level0 c).continuous⟩

@[simp] theorem level_base : level c A.sus.pt = 0 := level0_base c (0,A.pt) (.inl rfl)

theorem level_at (t : I) (y : A.carrier) :
    level c (A.meridian (t,y)) = min (peak t) (c.cut y) := rfl

def read (x : A.sus.carrier) : A.carrier :=
  if (Meridian.pick A x).1.val ≤ 1/2 then shave c (Meridian.pick A x).2 else A.pt

theorem read_at (t : I) (y : A.carrier) (h : level c (A.meridian (t,y)) ≠ 0) :
    read c (A.meridian (t,y)) = if t.val ≤ 1/2 then shave c y else A.pt := by
  have a : A.meridian (t,y) ≠ A.sus.pt := fun e => h (by rw [e,level_base])
  rw [read,Meridian.unique rfl a]

variable [CompactSpace A.carrier] [T2Space A.carrier]

theorem read_cont {T : Type} [TopologicalSpace T] {u : T → A.sus.carrier}
    {s : Set T} (hu : ContinuousOn u s)
    (h : ∀ t ∈ s, level c (u t) ≠ 0 ∧ level c (u t) ≠ 1) :
    ContinuousOn (fun t => read c (u t)) s := by
  let f : C(s,A.sus.carrier) := ⟨s.restrict u,continuousOn_iff_continuous_restrict.mp hu⟩
  rw [continuousOn_iff_continuous_restrict]
  apply Meridian.continuous (A := A) f
  let B := Meridian.graph (A := A) f
  have a (z : B) : level c (A.meridian z.val.2) ≠ 0 ∧ level c (A.meridian z.val.2) ≠ 1 := by
    rw [← z.property]
    exact h _ z.val.1.property
  have he (z : B) : read c (u z.val.1) =
      if z.val.2.1.val ≤ 1/2 then shave c z.val.2.2 else A.pt := by
    change read c (f z.val.1) = _
    rw [z.property]
    exact read_at c _ _ (a z).1
  change Continuous (fun z : B => read c (u z.val.1))
  simp_rw [he]
  refine continuous_if_le (by fun_prop) continuous_const (Continuous.continuousOn (by fun_prop))
    continuousOn_const ?_
  intro z hz
  apply c.final
  intro e
  apply (a z).2
  change min (peak z.val.2.1) (c.cut z.val.2.2) = 1
  rw [peak_mid hz,e,min_self]

end Barratt.Height

end

/-! A based deformation into the two-chart model. A meridian
traversal occurs within the middle band of the height. -/
noncomputable section
namespace Barratt.Height

open LoopFam Set
open scoped unitInterval

variable {A : Based} (c : PointCollar A)

def early : C(I,I) := ⟨fun t => clip (8*t.val-1),by fun_prop⟩
def progress : C(I,I) := ⟨fun t => clip (4*t.val-1),by fun_prop⟩

theorem progress_zero {t : I} (h : t.val ≤ 1/4) : progress t = 0 := clip_lo (by linarith)
theorem progress_one {t : I} (h : 1/2 ≤ t.val) : progress t = 1 := clip_hi (by linarith)

theorem early_in {t : I} (h : t.val ≤ 1/2) : progress (peak t) = early t := by
  change clip (4*(peak t).val-1) = clip (8*t.val-1)
  rw [peak_early h]
  congr 1
  ring

def prepare0 : C((I × A.carrier) × I,A.sus.carrier) :=
  ⟨fun p => A.meridian (blend (p.2,p.1.1,early p.1.1),c.move (c.move (p.1.2,p.2),p.2)),
    by fun_prop⟩

theorem prepare0_pt (p : I × A.carrier) (h : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = A.pt)
    (s : I) : (prepare0 c).curry p s = A.sus.pt := by
  apply A.meridian_base
  rcases h with a|a|a
  · have e : early 0 = 0 := clip_lo (by norm_num)
    exact .inl (by rw [a,e,blend_same])
  · have e : early 1 = 1 := clip_hi (by norm_num)
    exact .inr (.inl (by rw [a,e,blend_same]))
  · exact .inr (.inr (by rw [c.fixed _ a,c.fixed _ a,a]))

def prepare : C(A.sus.carrier,C(I,A.sus.carrier)) :=
  ⟨Quot.lift (prepare0 c).curry (fun p q h => ContinuousMap.ext fun s =>
    (prepare0_pt c p h.1 s).trans (prepare0_pt c q h.2 s).symm),
    continuous_quot_lift _ (prepare0 c).curry.continuous⟩

theorem prepare_pt (s : I) : prepare c A.sus.pt s = A.sus.pt :=
  prepare0_pt c (0,A.pt) (.inl rfl) s

theorem prepare_start (x : A.sus.carrier) : prepare c x 0 = x := by
  refine Quot.inductionOn x ?_
  rintro ⟨t,z⟩
  change A.meridian (blend (0,t,early t),c.move (c.move (z,0),0)) = A.meridian (t,z)
  rw [blend_left,c.start,c.start]

def collapse : C(A.sus.carrier,A.sus.carrier) := ⟨fun x => prepare c x 1,by fun_prop⟩

theorem collapse_at (t : I) (y : A.carrier) :
    collapse c (A.meridian (t,y)) = A.meridian (early t,shave c (shave c y)) := by
  change A.meridian (blend (1,t,early t),shave c (shave c y)) = _
  rw [blend_right]

theorem collapse_eval (x : A.sus.carrier) :
    collapse c x = A.meridian (progress (level c x),shave c (read c x)) := by
  obtain ⟨⟨t,z⟩,rfl⟩ := (AS.sus_collapse A).onto x
  rw [collapse_at]
  by_cases e : c.cut z = 1
  · have hh : level c (A.meridian (t,z)) = peak t := by
      rw [level_at,e,min_eq_left (show peak t ≤ 1 from (peak _).property.2)]
    by_cases h : level c (A.meridian (t,z)) = 0
    · have h' : peak t = 0 := hh.symm.trans h
      rw [h,progress_zero (by norm_num),A.meridian_base 0 _ (.inl rfl)]
      by_cases a : t.val ≤ 1/2
      · rw [← early_in a,h',progress_zero (by norm_num)]
        exact A.meridian_base _ _ (.inl rfl)
      · have ht : early t = 1 := clip_hi (by linarith)
        exact A.meridian_base _ _ (.inr (.inl ht))
    rw [read_at c t z h,hh]
    split
    · rw [early_in ‹_›]
    · rename_i ht
      rw [shave_pt,A.meridian_base _ _ (.inr (.inr rfl))]
      exact A.meridian_base _ _ (.inr (.inl (clip_hi (by linarith))))
  · have ez : shave c z = A.pt := c.final z e
    rw [ez,shave_pt,A.meridian_base _ _ (.inr (.inr rfl))]
    by_cases h : level c (A.meridian (t,z)) = 0
    · rw [h,progress_zero (by norm_num)]
      exact (A.meridian_base _ _ (.inl rfl)).symm
    rw [read_at c t z h,ez,ite_self,shave_pt]
    exact (A.meridian_base _ _ (.inr (.inr rfl))).symm

theorem collapse_low {x : A.sus.carrier} (h : (level c x).val ≤ 1/4) :
    collapse c x = A.sus.pt := by
  rw [collapse_eval,progress_zero h]
  exact A.meridian_base _ _ (.inl rfl)

theorem collapse_high {x : A.sus.carrier} (h : 1/2 ≤ (level c x).val) :
    collapse c x = A.sus.pt := by
  rw [collapse_eval,progress_one h]
  exact A.meridian_base _ _ (.inr (.inl rfl))

def prep (s : I) : A.sus.Map A.sus :=
  ⟨⟨fun x => prepare c x s,by fun_prop⟩,prepare_pt c s⟩

theorem prep_cls {T : Type} [TopologicalSpace T] (f : LoopFam T A.sus) :
    cls f = cls (push (prep c 1) f) := by
  apply cls_of_homotopic
  refine ⟨{ toFun := fun p => push (prep c p.1) f p.2
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := fun _ => rfl }⟩
  · apply Path.continuous_uncurry_iff.mp
    change Continuous fun z : (I × T) × I => prepare c (f z.1.2 z.2) z.1.1
    fun_prop
  · intro x
    apply Path.ext
    exact funext fun _ => prepare_start _ _

end Barratt.Height

end

/-! Choose the second cancellation so that both cancellations of a
three-letter word agree up to a homotopy with fixed endpoints. -/
noncomputable section
namespace Barratt.Height

open Reduced
open scoped unitInterval

structure Coherence (A : Based) where
  inv : Func A.carrier A
  rise : C(I × A.carrier,(J A).carrier)
  fall : C(I × A.carrier,(J A).carrier)
  square : C(I × I × A.carrier,(J A).carrier)
  rise_zero : ∀ x, rise (0,x) = 1
  rise_one : ∀ x, rise (1,x) = single A x * inv x
  fall_zero : ∀ x, fall (0,x) = 1
  fall_one : ∀ x, fall (1,x) = inv x * single A x
  sq_left : ∀ s x, square (0,s,x) = rise (s,x) * single A x
  sq_right : ∀ s x, square (1,s,x) = single A x * fall (s,x)
  sq_zero : ∀ s x, square (s,0,x) = single A x
  sq_one : ∀ s x, square (s,1,x) = single A x * (inv x * single A x)

variable {A : Based} [LocallyCompactSpace A.carrier]

theorem coherence_of_inverse (v : Func A.carrier A)
    (a : (combine (single A) v).Homotopic (nil _ _))
    (b : (combine v (single A)).Homotopic (nil _ _)) : Nonempty (Coherence A) := by
  obtain ⟨H⟩ := a.symm
  let e := translate (p := single A) (q := v) ⟨H.symm⟩ b
  let k : C(I × A.carrier,(J A).carrier) :=
    ⟨fun z => H z * single A z.2,continuous_pointwise A _ _ H.continuous (by fun_prop)⟩
  let p : Path (e (nil _ _)) (e (combine v (single A))) :=
    { toFun := k.curry
      continuous_toFun := k.curry.continuous
      source' := by
        apply ContinuousMap.ext
        intro x
        change H (0,x) * single A x = single A x * 1
        rw [H.apply_zero]
        exact (one_mul _).trans (mul_one _).symm
      target' := by
        apply ContinuousMap.ext
        intro x
        change H (1,x) * single A x = single A x * (v x * single A x)
        rw [H.apply_one]
        exact mul_assoc _ _ _ }
  obtain ⟨q,hq⟩ := path_onto e p
  obtain ⟨Q⟩ := hq.symm
  refine ⟨{ inv := v
            rise := H.toContinuousMap
            fall := ⟨fun z => q z.1 z.2,by fun_prop⟩
            square := ⟨fun z => Q (z.1,z.2.1) z.2.2,by fun_prop⟩
            rise_zero := fun x => H.apply_zero x
            rise_one := fun x => H.apply_one x
            fall_zero := fun x => DFunLike.congr_fun q.source x
            fall_one := fun x => DFunLike.congr_fun q.target x
            sq_left := fun s x => DFunLike.congr_fun (Q.apply_zero s) x
            sq_right := fun s x => DFunLike.congr_fun (Q.apply_one s) x
            sq_zero := fun s x => ?_
            sq_one := fun s x => DFunLike.congr_fun (Q.target s) x }⟩
  exact (DFunLike.congr_fun (Q.source s) x).trans (mul_one _)

def coherent (B : Based) [LocallyCompactSpace B.sus.carrier] : Coherence B.sus :=
  (coherence_of_inverse (revLetter B) (cancel B) (rev_cancel B)).some

end Barratt.Height

end

/-! Local word data over the two closed halves of the suspension.
A sheet has an overlap of positive width, while a view suffices to
read a path to the specified target. -/
noncomputable section
namespace Barratt.Height

open Reduced Set
open scoped unitInterval

variable {T S V : Type} [TopologicalSpace T] [TopologicalSpace S] [TopologicalSpace V]
    {A : Based} {s : Set T}

theorem piece (hs : IsClosed s) (q : C(T,ℝ)) (r : ℝ)
    {f g : T → V} (hf : ContinuousOn f (s ∩ {x | q x ≤ r}))
    (hg : ContinuousOn g (s ∩ {x | r ≤ q x}))
    (e : ∀ x ∈ s, q x = r → f x = g x) :
    ContinuousOn (fun x => if q x ≤ r then f x else g x) s := by
  let k := fun x => if q x ≤ r then f x else g x
  have a : ContinuousOn k (s ∩ {x | q x ≤ r}) := hf.congr (fun _ hx => if_pos hx.2)
  have b : ContinuousOn k (s ∩ {x | r ≤ q x}) := by
    refine hg.congr fun x hx => ?_
    unfold k
    split
    · exact e x hx.1 (le_antisymm ‹_› hx.2)
    · rfl
  exact (a.union_of_isClosed b (hs.inter (isClosed_le q.continuous continuous_const))
    (hs.inter (isClosed_le continuous_const q.continuous))).mono
      (fun x hx => (le_total (q x) r).imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩))

theorem mul_on [LocallyCompactSpace T] [LocallyCompactSpace A.carrier] (hs : IsClosed s)
    {f g : T → (J A).carrier} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => f x * g x) s := by
  letI := hs.locallyCompactSpace
  rw [continuousOn_iff_continuous_restrict] at hf hg ⊢
  exact continuous_pointwise A _ _ hf hg

def height (c : PointCollar A) (f : C(T,A.sus.carrier)) : C(T,ℝ) :=
  ⟨fun x => (level c (f x)).val,by fun_prop⟩

abbrev key (c : PointCollar A) (f : C(T,A.sus.carrier)) (x : T) := read c (f x)
abbrev token (c : PointCollar A) (f : C(T,A.sus.carrier)) (x : T) := single A (key c f x)

theorem key_cont [CompactSpace A.carrier] [T2Space A.carrier] {u : S → T} {a : Set S}
    (c : PointCollar A) (f : C(T,A.sus.carrier)) (hu : ContinuousOn u a)
    (h : ∀ x ∈ a, 0 < height c f (u x) ∧ height c f (u x) < 1) :
    ContinuousOn (fun x => key c f (u x)) a := by
  refine read_cont c (f.continuous.comp_continuousOn hu) ?_
  intro x hx
  obtain ⟨p,q⟩ := h x hx
  change 0 < (level c (f (u x))).val at p
  change (level c (f (u x))).val < 1 at q
  exact ⟨fun e => p.ne (congrArg Subtype.val e.symm),fun e => q.ne (congrArg Subtype.val e)⟩

structure View (c : PointCollar A) (f : C(T,A.sus.carrier)) where
  a : T → (J A).carrier
  b : T → (J A).carrier
  ha : ContinuousOn a {x | height c f x ≤ 1/2}
  hb : ContinuousOn b {x | 1/2 ≤ height c f x}
  meet : ∀ x, height c f x = 1/2 → b x = a x * token c f x

structure Sheet (c : PointCollar A) (f : C(T,A.sus.carrier)) where
  a : T → (J A).carrier
  b : T → (J A).carrier
  ha : ContinuousOn a {x | height c f x ≤ 3/5}
  hb : ContinuousOn b {x | 2/5 ≤ height c f x}
  meet : ∀ x, 2/5 ≤ height c f x → height c f x ≤ 3/5 → b x = a x * token c f x

variable {c : PointCollar A} {f : C(T,A.sus.carrier)}

def Sheet.view (s : Sheet c f) : View c f where
  a := s.a
  b := s.b
  ha := s.ha.mono (fun _ hx => le_trans hx (by norm_num : (1:ℝ)/2 ≤ 3/5))
  hb := s.hb.mono (fun _ hx => le_trans (by norm_num : (2:ℝ)/5 ≤ 1/2) hx)
  meet := fun x hx => s.meet x (by linarith) (by linarith)

def View.comp (v : View c f) (k : C(S,T)) : View c (f.comp k) where
  a := v.a ∘ k
  b := v.b ∘ k
  ha := v.ha.comp k.continuous.continuousOn (fun _ h => h)
  hb := v.hb.comp k.continuous.continuousOn (fun _ h => h)
  meet := fun x h => v.meet (k x) h

end Barratt.Height

end
