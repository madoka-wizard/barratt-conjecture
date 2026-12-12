import Barratt.Loops.Family
import Barratt.Topology.ExtendCollar

/-! A continuous operation joining a prefix to a reversed prefix, with
a common endpoint. It works for genuine loops in an arbitrary space. -/
noncomputable section
namespace Barratt.LoopFam
open scoped unitInterval
open unitInterval

def early : C(I,I) :=
  ⟨fun t => Set.projIcc 0 1 zero_le_one (2 * (t:ℝ)),by fun_prop⟩
def late : C(I,I) :=
  ⟨fun t => Set.projIcc 0 1 zero_le_one (2 * (t:ℝ)-1),by fun_prop⟩

@[simp] theorem early_zero : early 0 = 0 := by simp [early]
@[simp] theorem late_zero : late 0 = 0 := by norm_num [late]
@[simp] theorem early_one : early 1 = 1 := by norm_num [early]
@[simp] theorem late_one : late 1 = 1 := by norm_num [late]
theorem early_full {t : I} (h : 1/2 ≤ (t:ℝ)) : early t = 1 :=
  Set.projIcc_of_right_le zero_le_one (by linarith)
theorem late_empty {t : I} (h : (t:ℝ) ≤ 1/2) : late t = 0 :=
  Set.projIcc_of_le_left zero_le_one (by linarith)

variable {T V : Type} [TopologicalSpace T] [TopologicalSpace V] {v : V}

/-- The junction may be in the interior of a loop. -/
def splice (a b : Path v v) (k : I) (h : a k = b k) : Path v v where
  toFun t := if (t:ℝ) ≤ 1/2 then a (k * early t) else b (k * σ (late t))
  continuous_toFun := by
    refine continuous_if_le (by fun_prop) continuous_const
      (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)) ?_
    intro t ht
    rw [early_full ht.ge,late_empty ht.le,symm_zero,mul_one,h]
  source' := by simp
  target' := by norm_num

theorem continuous_splice (a b : C(T,Path v v)) (k : C(T,I))
    (h : ∀ x, a x (k x) = b x (k x)) :
    Continuous (fun x => splice (a x) (b x) (k x) (h x)) := by
  apply Path.continuous_uncurry_iff.mp
  change Continuous fun p : T × I =>
    if (p.2:ℝ) ≤ 1/2 then a p.1 (k p.1 * early p.2) else b p.1 (k p.1 * σ (late p.2))
  refine continuous_if_le (by fun_prop) continuous_const
    (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)) ?_
  intro p hp
  rw [early_full hp.ge,late_empty hp.le,symm_zero,mul_one,h]

theorem splice_zero (a b : Path v v) (h) : splice a b 0 h = Path.refl v := by
  apply Path.ext
  funext t
  change (if (t:ℝ) ≤ 1/2 then a (0 * early t) else b (0 * σ (late t))) = v
  simp

theorem splice_const (k : I) (h) :
    splice (Path.refl v) (Path.refl v) k h = Path.refl v := by
  apply Path.ext
  funext t
  change (if (t:ℝ) ≤ 1/2 then v else v) = v
  simp

theorem trans_eq (a b : Path v v) (t : I) : (a.trans b) t =
    if (t:ℝ) ≤ 1/2 then a (early t) else b (late t) := by
  rw [Path.trans_apply]
  split
  · have h := ‹(t:ℝ) ≤ 1/2›
    exact congrArg a (Set.projIcc_val zero_le_one
      (⟨2*(t:ℝ),(mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1,h⟩⟩ : I)).symm
  · have h := ‹¬ (t:ℝ) ≤ 1/2›
    exact congrArg b (Set.projIcc_val zero_le_one
      (⟨2*(t:ℝ)-1,two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le,t.2.2⟩⟩ : I)).symm

theorem splice_one (a b : Path v v) (h) : splice a b 1 h = a.trans b.symm := by
  apply Path.ext
  funext t
  change (if (t:ℝ) ≤ 1/2 then a (1 * early t) else b (1 * σ (late t))) = (a.trans b.symm) t
  rw [trans_eq,one_mul,one_mul]
  rfl

theorem splice_map {D E : Based} (u : D.Map E) (a b : Path D.pt D.pt) (k : I) (h) (h') :
    (loopMap u).f (splice a b k h) =
      splice ((loopMap u).f a) ((loopMap u).f b) k h' := by
  apply Path.ext
  funext t
  change u.f (if (t:ℝ) ≤ 1/2 then a (k * early t) else b (k * σ (late t))) =
    if (t:ℝ) ≤ 1/2 then u.f (a (k * early t)) else u.f (b (k * σ (late t)))
  split <;> rfl

theorem splice_congr {a b a' b' : Path v v} {k k' : I} {h h'}
    (ha : a = a') (hb : b = b') (hk : k = k') :
    splice a b k h = splice a' b' k' h' := by
  subst a' b' k'
  rfl

end Barratt.LoopFam

end

/-! Sliding the traversal times of separated loop families past one another. -/
noncomputable section
namespace Barratt.LoopFam
open scoped unitInterval
open Set Set.Icc

variable {T V : Type} [TopologicalSpace T] [TopologicalSpace V] {v : V} {D : Based}

theorem trans_right (a : Path v v) (t : I) : (a.trans (Path.refl v)) t = a (early t) := by
  rw [trans_eq]
  split
  · rfl
  · rw [early_full (le_of_not_ge ‹_›)]
    exact a.target.symm

theorem trans_left (a : Path v v) (t : I) : ((Path.refl v).trans a) t = a (late t) := by
  rw [trans_eq]
  split
  · rw [late_empty ‹_›]
    exact a.source.symm
  · rfl

@[fun_prop] theorem continuous_blend {u w s : T → I}
    (hu : Continuous u) (hw : Continuous w) (hs : Continuous s) :
    Continuous (fun x => convexComb (u x) (w x) (s x)) := by
  unfold convexComb
  fun_prop

theorem mul_unit_rel (f : LoopFam T D) (S : Set T) (h : ∀ x ∈ S, f x = Path.refl D.pt) :
    (mul f (unit T D)).HomotopicRel f S := by
  let L : I × T → Path D.pt D.pt := fun p =>
    { toFun := fun t => f p.2 (convexComb (early t) t p.1)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  refine ⟨{ toFun := L, continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_,
            prop' := ?_ }⟩
  · apply Path.continuous_uncurry_iff.mp
    change Continuous fun p : (I × T) × I => f p.1.2 (convexComb (early p.2) p.2 p.1.1)
    fun_prop
  · intro x
    apply Path.ext
    funext t
    change f x (convexComb (early t) t 0) = ((f x).trans (Path.refl D.pt)) t
    rw [convexComb_zero,trans_right]
  · intro x
    apply Path.ext
    funext t
    change f x (convexComb (early t) t 1) = f x t
    rw [convexComb_one]
  · intro s x hx
    apply Path.ext
    funext t
    change f x (convexComb (early t) t s) = ((f x).trans (Path.refl D.pt)) t
    rw [trans_right,h _ hx]
    rfl

private theorem closed_const [T2Space V] (f : C(T,Path v v)) :
    IsClosed {x | f x = Path.refl v} := by
  have he : {x | f x = Path.refl v} = ⋂ t : I, {x | f x t = v} := by
    ext x
    simp only [mem_setOf_eq,mem_iInter]
    exact ⟨fun h t => by rw [h]; rfl, fun h => Path.ext (funext h)⟩
  rw [he]
  exact isClosed_iInter fun t => isClosed_eq (by fun_prop) continuous_const

theorem commute_separated [T2Space D.carrier] (f g : LoopFam T D)
    (h : ∀ x, f x = Path.refl D.pt ∨ g x = Path.refl D.pt) :
    Commute (cls f) (cls g) := by
  classical
  let a : I × T → Path D.pt D.pt := fun p =>
    { toFun := fun t => g p.2 (convexComb (late t) (early t) p.1)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let b : I × T → Path D.pt D.pt := fun p =>
    { toFun := fun t => f p.2 (convexComb (early t) (late t) p.1)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have ca : Continuous a := by
    apply Path.continuous_uncurry_iff.mp
    change Continuous fun p : (I × T) × I =>
      g p.1.2 (convexComb (late p.2) (early p.2) p.1.1)
    fun_prop
  have cb : Continuous b := by
    apply Path.continuous_uncurry_iff.mp
    change Continuous fun p : (I × T) × I =>
      f p.1.2 (convexComb (early p.2) (late p.2) p.1.1)
    fun_prop
  change cls f * cls g = cls g * cls f
  rw [← cls_mul,← cls_mul]
  apply cls_of_homotopic
  refine ⟨{ toFun := fun p => if f p.2 = Path.refl D.pt then a p else b p,
            continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_ }⟩
  · refine Continuous.if ?_ ca cb
    intro p hp
    have hf : f p.2 = Path.refl D.pt :=
      (frontier_subset_iff_isClosed.mpr ((closed_const f).preimage continuous_snd)) hp
    have hg : g p.2 = Path.refl D.pt := by
      have m : p ∈ closure {x : I × T | f x.2 ≠ Path.refl D.pt} :=
        frontier_subset_closure (s := {x : I × T | f x.2 = Path.refl D.pt}ᶜ)
          (by rw [frontier_compl]; exact hp)
      exact closure_minimal (fun x hx => (h x.2).resolve_left hx)
        ((closed_const g).preimage continuous_snd) m
    apply Path.ext
    funext t
    change g p.2 (convexComb (late t) (early t) p.1) =
      f p.2 (convexComb (early t) (late t) p.1)
    rw [hf,hg]
    rfl
  · intro x
    split
    · apply Path.ext
      funext t
      change g x (convexComb (late t) (early t) 0) = ((f x).trans (g x)) t
      rw [convexComb_zero,show f x = Path.refl D.pt from ‹_›,trans_left]
    · apply Path.ext
      funext t
      change f x (convexComb (early t) (late t) 0) = ((f x).trans (g x)) t
      rw [convexComb_zero,(h x).resolve_left ‹_›,trans_right]
  · intro x
    split
    · apply Path.ext
      funext t
      change g x (convexComb (late t) (early t) 1) = ((g x).trans (f x)) t
      rw [convexComb_one,show f x = Path.refl D.pt from ‹_›,trans_right]
    · apply Path.ext
      funext t
      change f x (convexComb (early t) (late t) 1) = ((g x).trans (f x)) t
      rw [convexComb_one,(h x).resolve_left ‹_›,trans_left]

end Barratt.LoopFam

end

/-! Strict normalization along one coordinate of a product. In loop classes
this subtracts the restriction along the corresponding partial diagonal.
The construction is natural in the target without any group replacement. -/
noncomputable section
namespace Barratt
open scoped unitInterval
open LoopFam unitInterval

structure Face (T : Type) [TopologicalSpace T] where
  cut : C(T,I)
  move : C(T × I,T)
  erase : C(T,T)
  start : ∀ x, move (x,0) = x
  final : ∀ x, cut x ≠ 1 → move (x,1) = erase x
  zero : ∀ x, erase x = x → cut x = 0

namespace Face
variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {D E : Based}
  (e : Face T)

private theorem touch (f : LoopFam T D) (x : T) :
    f (e.move (x,1)) (e.cut x) = f (e.erase x) (e.cut x) := by
  by_cases h : e.cut x = 1
  · rw [h,Path.target,Path.target]
  · rw [e.final x h]

def norm (f : LoopFam T D) : LoopFam T D :=
  ⟨fun x => splice (f (e.move (x,1))) (f (e.erase x)) (e.cut x) (e.touch f x),
    continuous_splice ⟨fun x => f (e.move (x,1)),by fun_prop⟩ (f.comp e.erase) e.cut
      (e.touch f)⟩

theorem norm_at (f : LoopFam T D) (x : T) (h : e.erase x = x) :
    e.norm f x = Path.refl D.pt := by
  have hh : f (e.move (x,1)) 0 = f (e.erase x) 0 := by simp
  exact (splice_congr (h' := hh) (h := e.touch f x) rfl rfl (e.zero x h)).trans
    (splice_zero _ _ _)

theorem norm_base {f : LoopFam T D} {x : T}
    (a : f (e.move (x,1)) = Path.refl D.pt) (b : f (e.erase x) = Path.refl D.pt) :
    e.norm f x = Path.refl D.pt := by
  exact (splice_congr (h := e.touch f x) (h' := rfl) a b rfl).trans (splice_const _ _)

theorem continuous_norm [LocallyCompactSpace T] :
    Continuous (e.norm (D := D)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let a : LoopFam (LoopFam T D × T) D :=
    ⟨fun z => z.1 (e.move (z.2,1)),by fun_prop⟩
  let b : LoopFam (LoopFam T D × T) D := ⟨fun z => z.1 (e.erase z.2),by fun_prop⟩
  exact continuous_splice a b ⟨fun z => e.cut z.2,by fun_prop⟩ fun z =>
    e.touch z.1 z.2

theorem norm_push (u : D.Map E) (f : LoopFam T D) :
    e.norm (push u f) = push u (e.norm f) := by
  apply ContinuousMap.ext
  intro x
  exact (splice_map u _ _ _ (e.touch f x) (e.touch (push u f) x)).symm

structure Respects (d : Face S) (k : C(T,S)) : Prop where
  cut : ∀ x, d.cut (k x) = e.cut x
  move : ∀ x s, d.move (k x,s) = k (e.move (x,s))
  erase : ∀ x, d.erase (k x) = k (e.erase x)

theorem norm_comp {d : Face S} {k : C(T,S)} (h : e.Respects d k)
    (f : LoopFam S D) : (d.norm f).comp k = e.norm (f.comp k) := by
  apply ContinuousMap.ext
  intro x
  exact splice_congr (h := d.touch f (k x)) (h' := e.touch (f.comp k) x)
    (congrArg f (h.move x 1)) (congrArg f (h.erase x)) (h.cut x)

private def width : C(I × T,I) := ⟨fun z => max (e.cut z.2) (early z.1),by fun_prop⟩
private def shift : C(I × T,T) := ⟨fun z => e.move (z.2,σ (late z.1)),by fun_prop⟩

private theorem meet (f : LoopFam T D) (p : I × T) :
    f (e.shift p) (e.width p) = f (e.erase p.2) (e.width p) := by
  by_cases h : e.width p = 1
  · rw [h,Path.target,Path.target]
  have h₁ : e.cut p.2 ≠ 1 := fun hh => h (by
    change max (e.cut p.2) (early p.1) = 1
    rw [hh,max_eq_left (show early p.1 ≤ 1 from (early _).property.2)])
  have h₂ : (p.1:ℝ) ≤ 1/2 := by
    by_contra! hh
    apply h
    change max (e.cut p.2) (early p.1) = 1
    rw [early_full hh.le,max_eq_right (show e.cut p.2 ≤ 1 from (e.cut _).property.2)]
  simp only [shift,ContinuousMap.coe_mk,late_empty h₂,symm_zero,e.final _ h₁]

def Stable (S : Set T) : Prop :=
  (∀ x ∈ S, ∀ s, e.move (x,s) ∈ S) ∧ (∀ x ∈ S, e.erase x ∈ S)

def normDeform (f : LoopFam T D) (W : Set T) (hw : e.Stable W)
    (hf : ∀ x ∈ W, f x = Path.refl D.pt) :
    (e.norm f).HomotopyRel (mul f (inv (f.comp e.erase))) W := by
  refine  { toFun := fun p => splice (f (e.shift p)) (f (e.erase p.2)) (e.width p) (e.meet f p)
            continuous_toFun := continuous_splice (f.comp e.shift)
              ⟨fun p => f (e.erase p.2),by fun_prop⟩ e.width (e.meet f)
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }
  · intro x
    refine splice_congr (h' := e.touch f x) (congrArg f ?_) rfl ?_
    · simp [shift]
    · simp only [width,ContinuousMap.coe_mk,early_zero]
      exact max_eq_left (show 0 ≤ e.cut x from (e.cut x).property.1)
  · intro x
    have hh : f x 1 = f (e.erase x) 1 := by simp
    refine (splice_congr (h := e.meet f (1,x)) (h' := hh) (congrArg f ?_) rfl ?_).trans
      (splice_one _ _ _)
    · simp [shift,e.start]
    · simp only [width,ContinuousMap.coe_mk,early_one]
      exact max_eq_right (show e.cut x ≤ 1 from (e.cut x).property.2)
  · intro s x hx
    refine (splice_congr (h := e.meet f (s,x)) (h' := rfl)
      (hf _ (hw.1 x hx _)) (hf _ (hw.2 x hx)) rfl).trans ?_
    exact (splice_const _ _).trans
      (e.norm_base (hf _ (hw.1 x hx _)) (hf _ (hw.2 x hx))).symm

theorem norm_rel (f : LoopFam T D) (W : Set T) (hw : e.Stable W)
    (hf : ∀ x ∈ W, f x = Path.refl D.pt) :
    (e.norm f).HomotopicRel (mul f (inv (f.comp e.erase))) W :=
  ⟨e.normDeform f W hw hf⟩

def normPath (f : LoopFam T D) : Path (e.norm f) (mul f (inv (f.comp e.erase))) :=
  let H := e.normDeform f ∅ ⟨by simp,by simp⟩ (by simp)
  ⟨H.toContinuousMap.curry,ContinuousMap.ext H.apply_zero,ContinuousMap.ext H.apply_one⟩

theorem normPath_case (f : LoopFam T D) (s : I) (x : T) (t : I) :
    ∃ r, e.normPath f s x t = f (e.move (x,σ (late s))) r ∨
      e.normPath f s x t = f (e.erase x) r := by
  change ∃ r, splice _ _ _ (e.meet f (s,x)) t = _ ∨ splice _ _ _ (e.meet f (s,x)) t = _
  by_cases h : (t:ℝ) ≤ 1/2
  · exact ⟨e.width (s,x) * early t, .inl (if_pos h)⟩
  · exact ⟨e.width (s,x) * σ (late t), .inr (if_neg h)⟩

theorem norm_cls (f : LoopFam T D) :
    cls (e.norm f) = cls f * (cls (f.comp e.erase))⁻¹ := by
  rw [← cls_inv,← cls_mul]
  exact cls_of_homotopic (e.norm_rel f ∅ ⟨by simp,by simp⟩ (by simp)).homotopic

theorem norm_preserves (f : LoopFam T D) (W : Set T) (hw : e.Stable W)
    (hf : ∀ x ∈ W, f x = Path.refl D.pt) (he : ∀ x, e.erase x ∈ W) :
    (e.norm f).HomotopicRel f W := by
  have h : inv (f.comp e.erase) = unit T D :=
    ContinuousMap.ext fun x => inv_base (f := f.comp e.erase) (x := x) (hf _ (he x))
  have p := e.norm_rel f W hw hf
  rw [h] at p
  exact p.trans (mul_unit_rel _ W hf)

end Face
end Barratt

end
