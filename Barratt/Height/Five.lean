import Barratt.Topology.Identity
import Barratt.Height.Deform
import Barratt.Height.Avoid

/-! A Euclidean injection of the quotient cube. The extra coordinate
records the common weight, which is positive at every interior point. -/
noncomputable section
namespace Barratt.Height

open CubeMap
open scoped unitInterval

variable {N : Type} [Fintype N]

def mass (x : N → I) : ℝ := ∏ i, (x i).val * (1-(x i).val)

theorem mass_zero (x : N → I) (h : x ∈ Cube.boundary N) : mass x = 0 := by
  obtain ⟨i,hi⟩ := h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rcases hi with h|h <;> simp [h]

theorem mass_pos (x : N → I) (h : x ∉ Cube.boundary N) : 0 < mass x := by
  apply Finset.prod_pos
  intro i _
  refine mul_pos (lt_of_le_of_ne (x i).property.1 ?_) (sub_pos.mpr (lt_of_le_of_ne
    (x i).property.2 ?_))
  · exact fun e => h ⟨i,.inl (Subtype.ext e.symm)⟩
  · exact fun e => h ⟨i,.inr (Subtype.ext e)⟩

def encoded (N : Type) [Fintype N] : C((N → I),Option N → ℝ) :=
  ⟨fun x => fun i => Option.elim i (mass x) (fun j => mass x * (x j).val),by
    apply continuous_pi
    rintro (_|i)
    · change Continuous (mass (N := N))
      unfold mass
      fun_prop
    · change Continuous fun x : N → I => mass x * (x i).val
      unfold mass
      fun_prop⟩

theorem encoded_boundary (x : N → I) (h : x ∈ Cube.boundary N) : encoded N x = 0 := by
  funext i
  cases i <;> simp [encoded,mass_zero x h]

def embed (N : Type) [Fintype N] [Nonempty N] : C((sphere N).carrier, Option N → ℝ) :=
  ⟨Quot.lift (encoded N) (fun x y h =>
    (encoded_boundary x h.1).trans (encoded_boundary y h.2).symm),
    continuous_quot_lift _ (encoded N).continuous⟩

theorem embed_inj (N : Type) [Fintype N] [Nonempty N] : Function.Injective (embed N) := by
  intro a b
  refine Quot.inductionOn a ?_
  intro x
  refine Quot.inductionOn b ?_
  intro y h
  change encoded N x = encoded N y at h
  have e : mass x = mass y := congrFun h none
  by_cases hx : x ∈ Cube.boundary N
  · have hy : y ∈ Cube.boundary N := by
      by_contra hy
      exact (mass_pos y hy).ne (e.symm.trans (mass_zero x hx)).symm
    exact Quot.sound ⟨hx,hy⟩
  suffices x = y by rw [this]
  funext i
  have hi : mass x * (x i).val = mass y * (y i).val := congrFun h (some i)
  rw [← e] at hi
  exact Subtype.ext (mul_left_cancel₀ (mass_pos x hx).ne' hi)

end Barratt.Height

end

/-! A null family on the lower stage extends across a collar of the fat
wedge. Together with relative normalization this proves injectivity on
loop classes, with the subspace topology at every step. -/
noncomputable section
namespace Barratt.Height

open LoopFam Reduced Topology
open scoped unitInterval

variable {A D : Based} {m : ℕ} (c : PointCollar A)

private def wtime (t d : I) := t * clip (1 - 2 * (d:ℝ))

private theorem wtime_zero (d : I) : wtime 0 d = 0 := zero_mul _
private theorem wtime_one : wtime 1 0 = 1 := by simp [wtime,clip]
private theorem wtime_end (t d : I) (h : (d:ℝ) = 1/2) : wtime t d = 0 := by
  rw [wtime,h,clip_lo (by norm_num),mul_zero]

variable (f : LoopFam (St A (m+1)) D)
    (H : (f.comp (inc A (Nat.le_succ m))).Homotopy (unit _ D))

private theorem start (x : Tups A (m+1)) (h : (weight c (m+1) x : ℝ) ≤ 1/2) :
    H (0,spaceBelow m (lastStage c (m+1) x)) = f (lastStage c (m+1) x) :=
  (H.apply_zero _).trans (congrArg f (Subtype.ext (below_val _ (small_weight c x h))))

private def spread : C(I × Tups A (m+1),Path D.pt D.pt) :=
  ⟨fun z => if (weight c (m+1) z.2 : ℝ) ≤ 1/2 then
    H (wtime z.1 (weight c (m+1) z.2),spaceBelow m (lastStage c (m+1) z.2))
    else f (lastStage c (m+1) z.2),by
    apply continuous_if_le (by fun_prop) continuous_const
    · refine H.continuous.comp_continuousOn ((Continuous.continuousOn ?_).prodMk ?_)
      · unfold wtime
        fun_prop
      · exact below_cont (show C(I × Tups A (m+1),St A (m+1)) from
          ⟨fun z => lastStage c (m+1) z.2,by fun_prop⟩) (fun z hz => small_weight c z.2 hz)
    · exact Continuous.continuousOn (by fun_prop)
    · intro z hz
      rw [wtime_end _ _ hz]
      exact start c f H _ hz.le⟩

private theorem spread_fac (t : I) (x y : Tups A (m+1))
    (h : tup A (m+1) x = tup A (m+1) y) : spread c f H (t,x) = spread c f H (t,y) := by
  simp only [spread,ContinuousMap.coe_mk,last_eq c h,weight_eq c h]

private theorem spread_start (x : Tups A (m+1)) : spread c f H (0,x) = f (lastStage c (m+1) x) := by
  simp only [spread,ContinuousMap.coe_mk,wtime_zero]
  split
  · exact start c f H x ‹_›
  · rfl

private theorem spread_end (x : Tups A (m+1)) (hx : x ∈ wedge A (m+1)) :
    spread c f H (1,x) = Path.refl D.pt := by
  simp only [spread,ContinuousMap.coe_mk,weight_zero c hx,wtime_one,if_pos (show (↑(0:I):ℝ) ≤ 1/2 by
    norm_num)]
  exact H.apply_one _

variable [CompactSpace A.carrier] [T2Space A.carrier]

include c in
theorem pull_null (m : ℕ) (u : LoopFam (St A m) D)
    (h : cls (u.comp (proj A m)) = 1) : cls u = 1 := by
  induction m with
  | zero =>
    apply strict_null c u _ h
    rintro x ⟨i,_⟩
    exact Fin.elim0 i
  | succ m ih =>
    have h₀ : cls ((u.comp (inc A (Nat.le_succ m))).comp (proj A m)) = 1 := by
      rw [ContinuousMap.comp_assoc,pad_proj]
      exact cls_comp (g := unit _ D) h (pad A m)
    obtain ⟨H⟩ := homotopic_of_cls (g := unit _ D) (ih _ h₀)
    obtain ⟨g,e,eg⟩ := shave_cls c u
    exact e.trans (by_deform c g ((cls_comp e.symm _).trans h)
      (spread c u H) (spread_fac c u H) (fun x => (spread_start c u H x).trans (eg x).symm)
      (spread_end c u H))

include c in
theorem pull_power (m n : ℕ) (u : LoopFam (St A m) D)
    (h : cls (u.comp (proj A m)) ^ n = 1) : cls u ^ n = 1 := by
  obtain ⟨v,hv⟩ := repr_cls (cls u ^ n)
  rw [← hv]
  apply pull_null c
  rw [← pre_cls,hv,map_pow,pre_cls,h]

end Barratt.Height

end

/-! Interpolating from the total clock to the two half-clocks
identifies concatenation with multiplication of path classes. -/
noncomputable section
namespace Barratt.Height

open scoped unitInterval
open LoopFam

namespace Run

variable {T : Type} [TopologicalSpace T] {D : Based} {f g : T → Run D}

def split (a b : ℝ) (t : I) := if (t:ℝ) ≤ 1/2 then (2*t.val)*a else a+(2*t.val-1)*b

@[fun_prop] theorem continuous_split {a b : T → ℝ} {w : T → I} (ha : Continuous a)
    (hb : Continuous b) (hw : Continuous w) :
    Continuous (fun x => split (a x) (b x) (w x)) := by
  apply continuous_if_le (by fun_prop) continuous_const
  · exact Continuous.continuousOn (by fun_prop)
  · exact Continuous.continuousOn (by fun_prop)
  · intro x hx
    rw [hx]
    ring

def clock (a b : ℝ) (s t : I) := (1-s.val)*(t.val*(a+b)) + s.val*split a b t

@[fun_prop] theorem continuous_clock {a b : T → ℝ} {s w : T → I} (ha : Continuous a)
    (hb : Continuous b) (hs : Continuous s) (hw : Continuous w) :
    Continuous (fun x => clock (a x) (b x) (s x) (w x)) := by unfold clock; fun_prop

@[simp] theorem clock_first (a b : ℝ) (t : I) : clock a b 0 t = t.val*(a+b) := by simp [clock]
@[simp] theorem clock_last (a b : ℝ) (t : I) : clock a b 1 t = split a b t := by simp [clock]
@[simp] theorem clock_zero (a b : ℝ) (s : I) : clock a b s 0 = 0 := by norm_num [clock,split]
@[simp] theorem clock_one (a b : ℝ) (s : I) : clock a b s 1 = a+b := by
  norm_num [clock,split]
  ring

variable (h : Varies f) (k : Varies g)

def bending (h : Varies f) (k : Varies g) (z : I × T) : Path D.pt D.pt where
  toFun t := (f z.2 * g z.2).atTime (clock (f z.2).len (g z.2).len z.1 t)
  continuous_toFun := (h.mul k).read continuous_const (by fun_prop)
  source' := (f z.2 * g z.2).start _ (by simp)
  target' := (f z.2 * g z.2).stop _ (by simp)

theorem bending_cont : Continuous (bending h k) := by
  apply Path.continuous_uncurry_iff.mp
  exact (h.mul k).read continuous_fst.snd (continuous_clock (h.len.comp continuous_fst.snd)
    (k.len.comp continuous_fst.snd) continuous_fst.fst continuous_snd)

theorem split_eval (x : T) (t : I) :
    (f x * g x).atTime (split (f x).len (g x).len t) = ((loops h x).trans (loops k x)) t := by
  rw [Path.trans_apply,split]
  split
  · rename_i ht
    exact mul_left _ _ _ (mul_le_of_le_one_left (f x).nonneg (by linarith))
  · rename_i ht
    exact mul_end _ _ _ (mul_nonneg (by linarith) (g x).nonneg)

theorem mul_cls : cls (loops (h.mul k)) = cls (loops h) * cls (loops k) := by
  rw [← cls_mul]
  apply cls_of_homotopic
  refine ⟨{ toFun := bending h k, continuous_toFun := bending_cont h k,
            map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro x
    apply Path.ext
    funext t
    change (f x * g x).atTime (clock (f x).len (g x).len 0 t) = _
    rw [clock_first]
    rfl
  · intro x
    apply Path.ext
    funext t
    change (f x * g x).atTime (clock (f x).len (g x).len 1 t) = _
    rw [clock_last]
    exact split_eval h k x t

end Run

end Barratt.Height

end

/-! The two relevant uniform power bounds for the meridian evaluation
on the first five stages. -/
noncomputable section
namespace Barratt.Height

open LoopFam Reduced MulOpposite
open scoped unitInterval

variable {A : Based} {m r n : ℕ} (c : PointCollar A)

def unitLoop : LoopFam A.carrier A.sus := (eval c).comp (single A)

@[simp] theorem unitLoop_pt : unitLoop c A.pt = Path.refl A.sus.pt := by
  rw [unitLoop,ContinuousMap.comp_apply,single_pt,eval_one]

def mer (A : Based) : LoopFam A.carrier A.sus :=
  ⟨fun x => (show Path A.sus.pt A.sus.pt from
    { toFun := fun t => A.meridian (t,x)
      continuous_toFun := by fun_prop
      source' := A.meridian_base _ _ (.inl rfl)
      target' := A.meridian_base _ _ (.inr (.inl rfl)) }),by
    apply Path.continuous_uncurry_iff.mp
    change Continuous fun p : A.carrier × I => A.meridian (p.2,p.1)
    fun_prop⟩

theorem mer_pow (hr : idClass A ^ r = 1) : cls (mer A) ^ r = 1 := by
  let k : C((pointedMaps A A.sus).carrier,C(A.carrier,A.sus.carrier)) :=
    ⟨Subtype.val,continuous_subtype_val⟩
  let P := FundamentalGroup.map k (pointedMaps A A.sus).pt
  apply unop_injective
  rw [unop_pow,unop_one]
  change P (idClass A) ^ r = 1
  rw [← map_pow,hr,map_one]

theorem unitLoop_pow [LocallyCompactSpace A.carrier] (hr : idClass A ^ r = 1) :
    cls (unitLoop c) ^ r = 1 := by
  have e : unitLoop c = (mer A).comp (shave c) := by
    apply ContinuousMap.ext
    intro x
    apply Path.ext
    exact funext fun t => eval_single c x t
  rw [e]
  exact pre_power _ _ (mer_pow hr)

theorem eval_mul {T : Type} [TopologicalSpace T] (f g k : C(T,(J A).carrier))
    (hk : ∀ t, k t = f t * g t) :
    cls ((eval c).comp k) = cls ((eval c).comp f) * cls ((eval c).comp g) := by
  have h := (drive_varies c).comp f.continuous
  have q := (drive_varies c).comp g.continuous
  have e : (eval c).comp k = Run.loops (h.mul q) := by
    apply ContinuousMap.ext
    intro t
    apply Path.ext
    funext u
    change eval c (k t) u = _
    rw [eval_time,hk,map_mul]
    rfl
  rw [e]
  exact Run.mul_cls h q

def indexed (A : Based) (l : List (Fin m)) : C(Tups A m,(J A).carrier) :=
  ⟨fun x => word A (l.map x),continuous_family A l (fun i (x : Tups A m) => x i) continuous_apply⟩

variable (B : Based) [T2Space B.sus.sus.carrier] [CompactSpace B.sus.carrier] [T2Space B.sus.carrier]
    (d : PointCollar B.sus)

theorem eval_indexed (l : List (Fin m)) :
    cls ((eval d).comp (indexed B.sus l)) =
      (frame d (unitLoop d) (unitLoop_pt d) m).word l := by
  induction l with
  | nil =>
    have e : (eval d).comp (indexed B.sus ([] : List (Fin m))) = unit _ B.sus.sus :=
      ContinuousMap.ext fun _ => eval_one d
    rw [e,cls_unit,Frame.word]
  | cons i l ih =>
    let k := (single B.sus).comp (axis B.sus i).get
    have e (x : Tups B.sus m) :
        indexed B.sus (i::l) x = k x * indexed B.sus l x := rfl
    rw [eval_mul d k _ _ e,ih,Frame.word]
    rfl

theorem stage_power (hr : idClass B.sus ^ r = 1) (H : Bounds r n) (hm : m ≤ 5) :
    cls ((eval d).comp (incl B.sus m).f) ^ n = 1 := by
  apply pull_power d
  let l := List.ofFn (id : Fin m → Fin m)
  have e : (incl B.sus m).f.comp (proj B.sus m) = indexed B.sus l := by
    apply ContinuousMap.ext
    intro x
    change word B.sus (List.ofFn x) = word B.sus ((List.ofFn id).map x)
    rw [List.map_ofFn,Function.comp_id]
  rw [ContinuousMap.comp_assoc,e,eval_indexed]
  exact word_power d _ (unitLoop_pt d) hm H (unitLoop_pow d hr) l

end Barratt.Height

end

/-! Compression of James-space maps by the dimension of their source. -/
noncomputable section
namespace Barratt.Height

open Reduced Topology
open scoped unitInterval
attribute [local instance] Based.susp_compact Based.susp_t2

variable {W : Based} [CompactSpace W.carrier] [T2Space W.carrier]
    {K : Type} [TopologicalSpace K] {d m r : ℕ} (c : PointCollar W)

include c in
theorem lower_stage (f : C(K,St (W.susp d) (m+1))) (h : Avoid K (Times d (m+1))) :
    ∃ g : C(K,St (W.susp d) m),
      ((incl (W.susp d) (m+1)).f.comp f).Homotopic ((incl (W.susp d) m).f.comp g) := by
  let u := (vector c d (m+1)).comp f
  obtain ⟨a,η,hη,b,near,ha⟩ := h (1/8) (by norm_num) u
  let v : C(K,Times d (m+1) → ℝ) := ⟨fun x => a x - u x,by fun_prop⟩
  let F : C(I × K,St (W.susp d) (m+1)) :=
    ⟨fun z => deform c d (m+1) hη b (f z.2) (z.1,v z.2),by fun_prop⟩
  have E (x : K) : size (W.susp d) (F (1,x)).val ≤ m := by
    refine deform_end c hη b (f x) (v x) (near x) ?_
    obtain ⟨i,hi⟩ := ha x
    refine ⟨i,?_⟩
    change η ≤ |a x i - u x i + u x i|
    rw [sub_add_cancel]
    exact hi
  let g : C(K,St (W.susp d) m) :=
    ⟨fun x => sub (W.susp d) (F (1,x)).val (E x),
      (continuous_subtype_val.comp (F.curry 1).continuous).subtype_mk _⟩
  refine ⟨g,⟨{ toFun := fun z => (F z).val
               continuous_toFun := continuous_subtype_val.comp F.continuous
               map_zero_left := ?_
               map_one_left := fun _ => rfl }⟩⟩
  intro x
  exact congrArg Subtype.val (deform_start c hη b (f x) (v x))

include c in
theorem compress_stage (f : C(K,St (W.susp d) m)) (h : ∀ j, r < j → Avoid K (Times d j)) :
    ∃ g : C(K,St (W.susp d) r),
      ((incl (W.susp d) m).f.comp f).Homotopic ((incl (W.susp d) r).f.comp g) := by
  induction m with
  | zero =>
    exact ⟨(inc _ (Nat.zero_le r)).comp f,ContinuousMap.Homotopic.refl _⟩
  | succ m ih =>
    by_cases hm : m+1 ≤ r
    · exact ⟨(inc _ hm).comp f,ContinuousMap.Homotopic.refl _⟩
    obtain ⟨u,hu⟩ := lower_stage c f (h _ (lt_of_not_ge hm))
    obtain ⟨g,hg⟩ := ih u
    exact ⟨g,hu.trans hg⟩

include c in
theorem compress [CompactSpace K] (f : C(K,(J (W.susp d)).carrier))
    (h : ∀ j, r < j → Avoid K (Times d j)) :
    ∃ g : C(K,St (W.susp d) r), f.Homotopic ((incl (W.susp d) r).f.comp g) := by
  obtain ⟨m,u,hu⟩ := factor f
  have e : f = (incl (W.susp d) m).f.comp u := ContinuousMap.ext fun x => (hu x).symm
  rw [e]
  exact compress_stage c u h

end Barratt.Height

end

/-! Reduction from arbitrary sphere maps into JY to the first five
stages and exponent bounds for their meridian evaluations. -/
noncomputable section
namespace Barratt.Height

open Reduced LoopFam CubeMap
open scoped unitInterval
attribute [local instance] AS.cube_t2 AS.sphere_compact Y_t2 Y_compact X_t2

abbrev K := (sphere Sphere.I101).carrier

theorem dim_gap (m : ℕ) (h : 5 < m) : Avoid K (Times 18 m) := by
  apply avoid (embed Sphere.I101) (embed_inj _)
  rw [Fintype.card_option,Sphere.dimension,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  omega

theorem to_five (f : C(K,(J Y).carrier)) :
    ∃ g : C(K,St Y 5), f.Homotopic ((incl Y 5).f.comp g) := by
  letI := Moore2_compact
  letI := HP2_compact
  letI := Moore2_t2
  letI := HP2_t2
  letI := Moore2.smash_compact HP2
  letI := Moore2.smash_t2 HP2
  exact compress (d := 18) (r := 5) (Collar.moore.smash Collar.projective) f dim_gap

theorem map_power {r n : ℕ} (hr : idClass Y ^ r = 1) (H : Bounds r n)
    (w : C(K,(J Y).carrier)) : cls ((eval Collar.mixed).comp w) ^ n = 1 := by
  obtain ⟨g,hg⟩ := to_five w
  have E := cls_of_homotopic
    ((ContinuousMap.Homotopic.refl (eval Collar.mixed)).comp hg)
  rw [E,← ContinuousMap.comp_assoc]
  haveI : T2Space Z.sus.sus.carrier := X_t2
  haveI : CompactSpace Z.sus.carrier := Y_compact
  haveI : T2Space Z.sus.carrier := Y_t2
  exact pre_power g _ (stage_power Z Collar.mixed hr H (le_refl 5))

end Barratt.Height

end
