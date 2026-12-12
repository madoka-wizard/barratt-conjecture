import Barratt.Height.Bounded

/-! Detect a null class on a finite stage by its pullback, once
the restriction to the preceding stage has been normalized. -/
noncomputable section
namespace Barratt.Height

open LoopFam Reduced Topology
open scoped unitInterval

variable {A D : Based} {m : ℕ}

def pad (A : Based) (m : ℕ) : C(Tups A m,Tups A (m+1)) :=
  ⟨fun x => Fin.cons A.pt x,by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      exact continuous_const
    · simp only [Fin.cons_succ]
      exact continuous_apply j⟩

theorem pad_proj (A : Based) (m : ℕ) :
    (inc A (Nat.le_succ m)).comp (proj A m) = (proj A (m+1)).comp (pad A m) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change word A (List.ofFn x) = word A (List.ofFn (Fin.cons A.pt x : Tups A (m+1)))
  simp only [List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]
  exact (delete A [] _).symm

variable [CompactSpace A.carrier] [T2Space A.carrier]

theorem descend {V : Type} [TopologicalSpace V] (H : C(I × Tups A m,V))
    (h : ∀ t x y, tup A m x = tup A m y → H (t,x) = H (t,y)) :
    ∃ U : C(I × St A m,V), ∀ t x, U (t,proj A m x) = H (t,x) := by
  let k : C(Tups A m,C(I,V)) := (show C(Tups A m × I,V) from
    ⟨fun z => H (z.2,z.1),by fun_prop⟩).curry
  have P : Function.FactorsThrough k (proj A m) := by
    intro x y he
    exact ContinuousMap.ext fun t => h t x y (congrArg Subtype.val he)
  let u := (proj_quot A m).lift k P
  have e : u.comp (proj A m) = k := (proj_quot A m).lift_comp k P
  exact ⟨⟨fun z => u (z.2) z.1,by fun_prop⟩,
    fun t x => congrArg (fun q : C(Tups A m,C(I,V)) => q x t) e⟩

omit [CompactSpace A.carrier] [T2Space A.carrier] in
theorem eq_or_wedge {x y : Tups A m} (h : tup A m x = tup A m y) :
    x = y ∨ x ∈ wedge A m ∧ y ∈ wedge A m := by
  by_cases a : size A (tup A m x) = m
  · exact .inl (exact_unique h a)
  have b : size A (tup A m y) ≠ m := h ▸ a
  exact .inr ⟨not_not.mp (mt (exact_size x).mpr a),not_not.mp (mt (exact_size y).mpr b)⟩

theorem strict_null (c : PointCollar A) (f : LoopFam (St A m) D)
    (hf : ∀ x ∈ wedge A m, f (proj A m x) = Path.refl D.pt)
    (h : cls (f.comp (proj A m)) = 1) : cls f = 1 := by
  obtain ⟨H⟩ := rel_wedge c (f := f.comp (proj A m)) (g := unit _ D) hf (fun _ _ => rfl) h
  have fac : ∀ t x y, tup A m x = tup A m y → H (t,x) = H (t,y) := by
    intro t x y e
    rcases eq_or_wedge e with rfl|⟨hx,hy⟩
    · rfl
    · exact ((H.eq_fst t hx).trans (hf _ hx)).trans ((H.eq_fst t hy).trans (hf _ hy)).symm
  obtain ⟨U,hu⟩ := descend H.toContinuousMap fac
  apply cls_of_homotopic (g := unit _ D)
  refine ⟨{ toContinuousMap := U, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro y
    obtain ⟨x,rfl⟩ := proj_surj A m y
    exact (hu 0 _).trans (H.apply_zero _)
  · intro y
    obtain ⟨x,rfl⟩ := proj_surj A m y
    exact (hu 1 _).trans (H.apply_one _)

theorem by_deform (c : PointCollar A) (f : LoopFam (St A m) D)
    (h : cls (f.comp (proj A m)) = 1)
    (K : C(I × Tups A m,Path D.pt D.pt))
    (fac : ∀ t x y, tup A m x = tup A m y → K (t,x) = K (t,y))
    (h₀ : ∀ x, K (0,x) = f (proj A m x))
    (h₁ : ∀ x ∈ wedge A m, K (1,x) = Path.refl D.pt) : cls f = 1 := by
  obtain ⟨U,hu⟩ := descend K fac
  let g : LoopFam (St A m) D := U.curry 1
  have hg : cls f = cls g := by
    apply cls_of_homotopic
    refine ⟨{ toContinuousMap := U, map_zero_left := ?_, map_one_left := fun _ => rfl }⟩
    intro y
    obtain ⟨x,rfl⟩ := proj_surj A m y
    exact (hu 0 x).trans (h₀ x)
  exact hg.trans (strict_null c g (fun x hx => (hu 1 x).trans (h₁ x hx))
    ((cls_comp hg.symm _).trans h))

end Barratt.Height

end

/-! Simultaneous deformation of every letter in a finite stage.
This commutes with deletion even along intersections of faces. -/
noncomputable section
namespace Barratt.Height

open LoopFam Reduced Topology
open scoped unitInterval

variable {A D : Based} {m : ℕ}

def clip : C(ℝ,I) := ⟨Set.projIcc 0 1 zero_le_one,by fun_prop⟩

theorem clip_lo {a : ℝ} (h : a ≤ 0) : clip a = 0 := Set.projIcc_of_le_left zero_le_one h
theorem clip_hi {a : ℝ} (h : 1 ≤ a) : clip a = 1 := Set.projIcc_of_right_le zero_le_one h
theorem clip_val (t : I) : clip t = t := by
  exact Set.projIcc_of_mem zero_le_one t.property

def spaceBelow (m : ℕ) (w : St A (m+1)) : St A m :=
  if h : size A w.val ≤ m then sub A w.val h else (stage A m).pt

theorem below_val (w : St A (m+1)) (h : size A w.val ≤ m) :
    (spaceBelow m w).val = w.val := by rw [spaceBelow,dif_pos h]; rfl

theorem below_cont {T : Type} [TopologicalSpace T] (f : C(T,St A (m+1)))
    {s : Set T} (h : ∀ t ∈ s, size A (f t).val ≤ m) :
    ContinuousOn (fun t => spaceBelow m (f t)) s := by
  apply IsEmbedding.subtypeVal.continuousOn_iff.mpr
  exact (continuous_subtype_val.comp f.continuous).continuousOn.congr
    (fun t ht => below_val _ (h t ht))

variable (c : PointCollar A)

def move (m : ℕ) : C(I × Tups A m,Tups A m) :=
  ⟨fun z i => c.move (z.2 i,z.1),by fun_prop⟩

theorem move_at (x : Tups A m) : move c m (0,x) = x := funext fun _ => c.start _

theorem move_eq {x y : Tups A m} (t : I) (h : tup A m x = tup A m y) :
    tup A m (move c m (t,x)) = tup A m (move c m (t,y)) := by
  let k : A.Map A :=
    ⟨⟨fun a => c.move (a,t),by fun_prop⟩,c.fixed _ rfl t⟩
  have E (z : Tups A m) : (Reduced.map k).f (tup A m z) = tup A m (move c m (t,z)) := by
    change word A ((List.ofFn z).map k.f) = word A (List.ofFn _)
    rw [List.map_ofFn]
    rfl
  rw [← E,← E,h]

def weight (m : ℕ) : C(Tups A m,I) := ⟨fun x => ∏ i, c.cut (x i),by fun_prop⟩

theorem weight_zero {x : Tups A m} (h : x ∈ wedge A m) : weight c m x = 0 := by
  obtain ⟨i,hi⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (c.zero _ hi)

theorem weight_eq {x y : Tups A m} (h : tup A m x = tup A m y) :
    weight c m x = weight c m y := by
  rcases eq_or_wedge h with rfl|⟨a,b⟩
  · rfl
  · rw [weight_zero c a,weight_zero c b]

def lastStage (m : ℕ) : C(Tups A m,St A m) :=
  ⟨fun x => proj A m (move c m (1,x)),by fun_prop⟩

theorem last_eq {x y : Tups A m} (h : tup A m x = tup A m y) :
    lastStage c m x = lastStage c m y := Subtype.ext (move_eq c 1 h)

theorem small_weight (x : Tups A (m+1)) (h : (weight c (m+1) x : ℝ) ≤ 1/2) :
    size A (lastStage c (m+1) x).val ≤ m := by
  obtain ⟨i,hi⟩ : ∃ i, c.cut (x i) ≠ 1 := by
    by_contra! h'
    have hw : weight c (m+1) x = 1 := by
      change ∏ i, c.cut (x i) = 1
      exact Finset.prod_eq_one fun i _ => h' i
    rw [hw] at h
    norm_num at h
  exact (small_iff (move c (m+1) (1,x))).mpr ⟨i,c.final _ hi⟩

theorem shave_cls [CompactSpace A.carrier] [T2Space A.carrier] (f : LoopFam (St A m) D) :
    ∃ g : LoopFam (St A m) D, cls f = cls g ∧ ∀ x, g (proj A m x) = f (lastStage c m x) := by
  let F : C(I × Tups A m,Path D.pt D.pt) := (f.comp (proj A m)).comp (move c m)
  have he (t : I) (x y : Tups A m) (h : tup A m x = tup A m y) : F (t,x) = F (t,y) :=
    congrArg f (Subtype.ext (move_eq c t h))
  obtain ⟨U,hu⟩ := descend F he
  refine ⟨U.curry 1,cls_of_homotopic ?_,hu 1⟩
  refine ⟨{ toContinuousMap := U, map_zero_left := ?_, map_one_left := fun _ => rfl }⟩
  intro w
  obtain ⟨x,rfl⟩ := proj_surj A m w
  exact (hu 0 x).trans (congrArg (f.comp (proj A m)) (move_at c x))

end Barratt.Height

end

/-! Moore loops, read at arbitrary real times. Keeping the clock
separate gives literal associativity and permits stopping halfway
through the last letter without dividing by the duration. -/
noncomputable section
namespace Barratt.Height

open scoped unitInterval

structure Run (D : Based) where
  len : ℝ
  atTime : ℝ → D.carrier
  nonneg : 0 ≤ len
  start : ∀ t, t ≤ 0 → atTime t = D.pt
  stop : ∀ t, len ≤ t → atTime t = D.pt

namespace Run

variable {D : Based} {T S : Type} [TopologicalSpace T] [TopologicalSpace S]

@[ext] theorem ext {p q : Run D} (h : p.len = q.len) (e : ∀ t, p.atTime t = q.atTime t) :
    p = q := by
  cases p
  cases q
  exact (by congr; exact funext e)

def append (p q : Run D) : Run D where
  len := p.len + q.len
  atTime t := if t ≤ p.len then p.atTime t else q.atTime (t - p.len)
  nonneg := add_nonneg p.nonneg q.nonneg
  start t h := by rw [if_pos (h.trans p.nonneg),p.start _ h]
  stop t h := by
    split
    · exact p.stop _ (by linarith [q.nonneg])
    · exact q.stop _ (by linarith)

def empty (D : Based) : Run D := ⟨0,fun _ => D.pt,le_rfl,fun _ _ => rfl,fun _ _ => rfl⟩

instance : Monoid (Run D) where
  one := empty D
  mul := append
  one_mul p := by
    apply ext
    · exact zero_add _
    · intro t
      change (if t ≤ 0 then D.pt else p.atTime (t-0)) = _
      split
      · exact (p.start t ‹_›).symm
      · rw [sub_zero]
  mul_one p := by
    apply ext
    · exact add_zero _
    · intro t
      change (if t ≤ p.len then p.atTime t else D.pt) = _
      split
      · rfl
      · exact (p.stop t (le_of_not_ge ‹_›)).symm
  mul_assoc p q r := by
    apply ext
    · exact add_assoc _ _ _
    · intro t
      change (append (append p q) r).atTime t = (append p (append q r)).atTime t
      simp only [append]
      by_cases h : t ≤ p.len
      · rw [if_pos (show t ≤ p.len + q.len by linarith [q.nonneg]),if_pos h,if_pos h]
      by_cases k : t ≤ p.len + q.len
      · rw [if_pos k,if_neg h,if_neg h,if_pos (show t - p.len ≤ q.len by linarith)]
      · rw [if_neg k,if_neg h,if_neg (show ¬t - p.len ≤ q.len by linarith),sub_add_eq_sub_sub]

@[simp] theorem one_len : (1 : Run D).len = 0 := rfl
@[simp] theorem one_time (t : ℝ) : (1 : Run D).atTime t = D.pt := rfl
@[simp] theorem mul_len (p q : Run D) : (p*q).len = p.len + q.len := rfl

theorem mul_left (p q : Run D) (t : ℝ) (h : t ≤ p.len) : (p*q).atTime t = p.atTime t :=
  if_pos h

theorem mul_right (p q : Run D) (t : ℝ) (h : p.len ≤ t) :
    (p*q).atTime t = q.atTime (t-p.len) := by
  rcases h.eq_or_lt with h|h
  · subst t
    rw [mul_left p q _ le_rfl,p.stop _ le_rfl,sub_self,q.start _ le_rfl]
  · exact if_neg h.not_ge

theorem mul_end (p q : Run D) (t : ℝ) (h : 0 ≤ t) :
    (p*q).atTime (p.len+t) = q.atTime t := by
  rw [mul_right _ _ _ (by linarith),add_sub_cancel_left]

structure Varies (f : T → Run D) : Prop where
  len : Continuous (fun x => (f x).len)
  travel : Continuous (fun z : T × ℝ => (f z.1).atTime z.2)

variable {f g : T → Run D}

theorem Varies.read (h : Varies f) {x : S → T} {t : S → ℝ} (hx : Continuous x)
    (ht : Continuous t) : Continuous (fun s => (f (x s)).atTime (t s)) :=
  h.travel.comp (hx.prodMk ht)

theorem Varies.readOn (h : Varies f) {x : S → T} {t : S → ℝ} {a : Set S} (hx : ContinuousOn x a)
    (ht : ContinuousOn t a) : ContinuousOn (fun s => (f (x s)).atTime (t s)) a :=
  h.travel.comp_continuousOn (hx.prodMk ht)

theorem Varies.comp (h : Varies f) {k : S → T} (hk : Continuous k) : Varies (fun s => f (k s)) :=
  ⟨h.len.comp hk,h.read (hk.comp continuous_fst) continuous_snd⟩

theorem Varies.one : Varies (fun _ : T => (1 : Run D)) :=
  ⟨continuous_const,continuous_const⟩

theorem Varies.mul (h : Varies f) (k : Varies g) : Varies (fun x => f x * g x) := by
  refine ⟨h.len.add k.len,?_⟩
  have hc := h.len.comp (continuous_fst (Y := ℝ))
  change Continuous fun z : T × ℝ => if z.2 ≤ (f z.1).len then (f z.1).atTime z.2 else
    (g z.1).atTime (z.2 - (f z.1).len)
  refine continuous_if_le continuous_snd hc h.travel.continuousOn
    (k.read continuous_fst (continuous_snd.sub hc)).continuousOn ?_
  intro z hz
  change z.2 = (f z.1).len at hz
  rw [(f z.1).stop _ hz.ge,hz,sub_self,(g z.1).start _ le_rfl]

def loops (h : Varies f) : LoopFam T D :=
  ⟨fun x =>
    { toFun := fun t => (f x).atTime ((t:ℝ)*(f x).len)
      continuous_toFun := h.read continuous_const (by fun_prop)
      source' := (f x).start _ (by simp)
      target' := (f x).stop _ (by simp) },by
    apply Path.continuous_uncurry_iff.mp
    exact h.read continuous_fst (continuous_snd.subtype_val.mul (h.len.comp continuous_fst))⟩

theorem loops_eval (h : Varies f) (x : T) (t : I) :
    loops h x t = (f x).atTime ((t:ℝ)*(f x).len) := rfl

end Run

end Barratt.Height

end

/-! A multiplicative Moore loop on the reduced product, with continuous
duration and real-time evaluation for the final topology. -/
noncomputable section
namespace Barratt.Height

open Reduced Topology
open scoped unitInterval

variable {A : Based} (c : PointCollar A)

def single (A : Based) : C(A.carrier,(J A).carrier) :=
  ⟨fun y => word A [y],continuous_family A [()] (fun _ => id) (fun _ => continuous_id)⟩

@[simp] theorem single_pt (A : Based) : single A A.pt = 1 := delete A [] []

def shave : C(A.carrier,A.carrier) := ⟨fun x => c.move (x,1),by fun_prop⟩

@[simp] theorem shave_pt : shave c A.pt = A.pt := c.fixed _ rfl _

def atom (x : A.carrier) : Run A.sus where
  len := (c.cut x : ℝ)
  atTime t := A.meridian (clip t,shave c x)
  nonneg := (c.cut x).property.1
  start t h := A.meridian_base _ _ (.inl (clip_lo h))
  stop t h := by
    by_cases e : c.cut x = 1
    · rw [e] at h
      exact A.meridian_base _ _ (.inr (.inl (clip_hi h)))
    · exact A.meridian_base _ _ (.inr (.inr (c.final x e)))

theorem atom_varies : Run.Varies (atom c) where
  len := c.cut.continuous.subtype_val
  travel := by
    change Continuous fun z : A.carrier × ℝ => A.meridian (clip z.2,shave c z.1)
    fun_prop

theorem atom_time (x : A.carrier) (t : I) :
    (atom c x).atTime (t.val*(atom c x).len) = A.meridian (t,shave c x) := by
  change A.meridian (clip (t.val * (c.cut x:ℝ)),shave c x) = _
  by_cases e : c.cut x = 1
  · rw [e,show ((1:I):ℝ) = 1 from rfl,mul_one,clip_val]
  · exact (A.meridian_base _ _ (.inr (.inr (c.final x e)))).trans
      (A.meridian_base _ _ (.inr (.inr (c.final x e)))).symm

@[simp] theorem atom_pt : atom c A.pt = 1 := by
  apply Run.ext
  · change (c.cut A.pt:ℝ) = 0
    rw [c.zero _ rfl]; rfl
  · intro t
    exact A.meridian_base _ _ (.inr (.inr (shave_pt c)))

def drive : (J A).carrier →* Run A.sus where
  toFun := Quot.lift (fun l : List A.carrier => (l.map (atom c)).prod) (by
    intro x y h
    cases h with
    | erase l r => simp)
  map_one' := rfl
  map_mul' x y := by
    refine induction_word A x (fun l => ?_)
    refine induction_word A y (fun k => ?_)
    change ((l ++ k).map (atom c)).prod = (l.map (atom c)).prod * (k.map (atom c)).prod
    rw [List.map_append,List.prod_append]

theorem drive_word (l : List A.carrier) :
    drive c (word A l) = (l.map (atom c)).prod := rfl

theorem drive_single (x : A.carrier) : drive c (single A x) = atom c x := mul_one _

theorem drive_tuple (n : ℕ) :
    Run.Varies (fun z : Tups A n => drive c (tup A n z)) := by
  induction n with
  | zero =>
    have e : (fun z : Tups A 0 => drive c (tup A 0 z)) = fun _ => 1 := by
      funext z
      change drive c (word A (List.ofFn z)) = _
      simp [drive_word]
    rw [e]
    exact .one
  | succ n ih =>
    let k (z : Tups A (n+1)) (i : Fin n) := z i.succ
    have e : (fun z : Tups A (n+1) => drive c (tup A (n+1) z)) =
        fun z => atom c (z 0) * drive c (tup A n (k z)) := by
      funext z
      change drive c (word A (List.ofFn z)) = _ * drive c (word A (List.ofFn (k z)))
      rw [List.ofFn_succ,drive_word,drive_word,List.map_cons,List.prod_cons]
    rw [e]
    exact ((atom_varies c).comp (continuous_apply 0)).mul
      (ih.comp (show Continuous k from continuous_pi fun i => continuous_apply i.succ))

theorem drive_varies : Run.Varies (drive c) where
  len := (Reduced.continuous_iff A _).mpr fun n => (drive_tuple c n).len
  travel := by
    have h (x : (J A).carrier) : Continuous (drive c x).atTime := by
      refine induction_word A x ?_
      intro l
      have t := (drive_tuple c l.length).read (continuous_const (y := l.get))
        (continuous_id (X := ℝ))
      simpa only [tup,ContinuousMap.coe_mk,List.ofFn_get,id] using t
    let u : (J A).carrier → C(ℝ,A.sus.carrier) := fun x => ⟨_,h x⟩
    have hu : Continuous u := by
      rw [Reduced.continuous_iff]
      intro n
      exact ContinuousMap.continuous_of_continuous_uncurry _ (drive_tuple c n).travel
    exact ContinuousMap.continuous_uncurry_of_continuous ⟨u,hu⟩

def eval : LoopFam (J A).carrier A.sus := Run.loops (drive_varies c)

theorem eval_time (w : (J A).carrier) (t : I) :
    eval c w t = (drive c w).atTime (t.val*(drive c w).len) := rfl

@[simp] theorem eval_one : eval c 1 = Path.refl A.sus.pt := by
  apply Path.ext
  funext t
  change eval c 1 t = A.sus.pt
  rw [eval_time,map_one,Run.one_time]

theorem eval_single (x : A.carrier) (t : I) :
    eval c (single A x) t = A.meridian (t,shave c x) := by
  rw [eval_time,drive_single,atom_time]

end Barratt.Height

end
