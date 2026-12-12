import Barratt.DoubleLoop.Strong

/-! A collar on every James stage, obtained by shaving every letter.
Hence equality of classes of based loop families upgrades to a pointed
homotopy there. -/
noncomputable section
namespace Barratt.Cohen

open Height LoopFam Reduced
open scoped unitInterval

variable {A E : Based}

theorem point_iff [LocallyCompactSpace A.carrier] (c : PointCollar A)
    (u v : LoopFam A.carrier E)
    (p : u A.pt = Path.refl E.pt) (q : v A.pt = Path.refl E.pt) :
    u.HomotopicRel v {A.pt} ↔ cls u = cls v := by
  refine ⟨fun h => cls_of_homotopic h.homotopic,fun h => ?_⟩
  let a : Axis A.carrier A :=
    ⟨ContinuousMap.id _,⟨Prod.snd,continuous_snd⟩,fun _ => rfl,fun _ _ => rfl⟩
  let e := a.face c
  have he : e.Stable {A.pt} ∧ ∀ x, e.erase x ∈ ({A.pt} : Set A.carrier) := by
    refine ⟨⟨?_,fun _ _ => rfl⟩,fun _ => rfl⟩
    rintro x hx t
    change x = A.pt at hx
    exact (c.fixed x hx t).trans hx
  refine Face.rel_of_cls [e] _ ?_ ?_ ?_ ?_ h
  · intro l hl
    rw [List.mem_singleton.mp hl]
    exact he
  · intro f x hx
    exact a.at_point c f x hx
  · intro x hx
    exact (congrArg u (show x = A.pt from hx)).trans p
  · intro x hx
    exact (congrArg v (show x = A.pt from hx)).trans q

variable (c : PointCollar A)

def slide (t : I) : A.Map A :=
  ⟨⟨fun x => c.move (x,t),by fun_prop⟩,c.fixed _ rfl t⟩

theorem short_slide (w : (J A).carrier) (h : (drive c w).len < 1) :
    (Reduced.map (slide c 1)).f w = (J A).pt := by
  induction w using induction_word A with
  | _ l =>
    induction l with
    | nil => rfl
    | cons x l ih =>
      change (c.cut x : ℝ) + (drive c (word A l)).len < 1 at h
      have hy : (c.cut x : ℝ) < 1 := lt_of_le_of_lt (le_add_of_nonneg_right
        (drive c (word A l)).nonneg) h
      have hx : c.cut x ≠ 1 := fun e => by rw [e] at hy; exact lt_irrefl (1:ℝ) hy
      have hp : (slide c 1).f x = A.pt := c.final x hx
      change word A ((slide c 1).f x :: l.map (slide c 1).f) = _
      rw [hp]
      refine (delete A [] _).trans ?_
      exact ih (lt_of_le_of_lt (le_add_of_nonneg_left (c.cut x).property.1) h)

variable [CompactSpace A.carrier] [T2Space A.carrier]

theorem deformation (m : ℕ) :
    ∃ k : C(I × St A m,St A m), ∀ t w, (k (t,w)).val = (Reduced.map (slide c t)).f w.val := by
  have P (t : I) (x y : Tups A m) (h : tup A m x = tup A m y) :
      ((proj A m).comp (move c m)) (t,x) = ((proj A m).comp (move c m)) (t,y) :=
    Subtype.ext (move_eq c t h)
  obtain ⟨k,hk⟩ := Height.descend _ P
  refine ⟨k,fun t w => ?_⟩
  obtain ⟨x,rfl⟩ := proj_surj A _ w
  rw [hk]
  change word A (List.ofFn _) = word A ((List.ofFn x).map (slide c t).f)
  rw [List.map_ofFn]
  rfl

def stageCollar (m : ℕ) : PointCollar (stage A m) where
  cut := ⟨fun w => clip (drive c w.val).len,
    clip.continuous.comp ((drive_varies c).len.comp continuous_subtype_val)⟩
  move := ⟨fun z => (deformation c m).choose (z.2,z.1),by fun_prop⟩
  start w := by
    apply Subtype.ext
    refine ((deformation c m).choose_spec 0 w).trans ?_
    refine induction_word A w.val (fun l => ?_)
    change word A (l.map (slide c 0).f) = word A l
    have e : ⇑(slide c 0).f = id := funext c.start
    rw [e,List.map_id]
  zero w h := by subst w;exact clip_lo le_rfl
  fixed w h t := by
    subst w
    apply Subtype.ext
    exact (deformation c m).choose_spec t (stage A m).pt
  final w h := by
    apply Subtype.ext
    refine ((deformation c m).choose_spec 1 w).trans ?_
    exact short_slide c w.val (lt_of_not_ge (fun he => h (clip_hi he)))

end Barratt.Cohen

end

/-! Looping a based family. A simultaneous diagonal loop can be
split into two successive traversals, naturally in the parameter
space, including for non-locally compact parameter spaces. -/
noncomputable section
namespace Barratt.Cohen

namespace Second
open Height LoopFam
open scoped unitInterval

variable {A E : Based} {U : Type} [TopologicalSpace U] (u : LoopFam U A)

def along (f : C(A.carrier,E.carrier)) (h : f A.pt = E.pt) : LoopFam U E := push ⟨f,h⟩ u

theorem along_at (f : C(A.carrier,E.carrier)) (h : f A.pt = E.pt) (x : U) (t : I) :
    along u f h x t = f (u x t) := rfl

theorem along_rel {f g : C(A.carrier,E.carrier)}
    (p : f A.pt = E.pt) (q : g A.pt = E.pt)
    (h : f.HomotopicRel g {A.pt}) : (along u f p).Homotopic (along u g q) := by
  obtain ⟨H⟩ := h
  let k (z : I × U) : Path E.pt E.pt :=
    { toFun := fun t => H (z.1,u z.2 t)
      continuous_toFun := by fun_prop
      source' := by rw [Path.source]; exact (H.eq_fst _ (x := A.pt) rfl).trans p
      target' := by rw [Path.target]; exact (H.eq_fst _ (x := A.pt) rfl).trans p }
  refine ⟨{ toFun := k,continuous_toFun := ?_,map_zero_left := ?_,map_one_left := ?_ }⟩
  · apply Path.continuous_uncurry_iff.mp
    change Continuous fun z : (I × U) × I => H (z.1.1,u z.1.2 z.2)
    fun_prop
  · intro x
    exact Path.ext (funext fun t => H.apply_zero (u x t))
  · intro x
    exact Path.ext (funext fun t => H.apply_one (u x t))

variable (k : C(A.carrier × A.carrier,E.carrier)) (h : k (A.pt,A.pt) = E.pt)

def diag : C(A.carrier,E.carrier) := ⟨fun x => k (x,x),by fun_prop⟩
def col : C(A.carrier,E.carrier) := ⟨fun x => k (x,A.pt),by fun_prop⟩
def row : C(A.carrier,E.carrier) := ⟨fun x => k (A.pt,x),by fun_prop⟩

def spread (s t : I) := (blend (s,t,LoopFam.early t),blend (s,t,LoopFam.late t))

include h in
theorem binary :
    cls (along u (diag k) h) = cls (along u (col k) h) * cls (along u (row k) h) := by
  rw [← cls_mul]
  let w (z : I × U) : Path E.pt E.pt :=
    { toFun := fun t => k (u z.2 (spread z.1 t).1,u z.2 (spread z.1 t).2)
      continuous_toFun := by unfold spread;fun_prop
      source' := by simp [spread,h]
      target' := by simp [spread,h] }
  apply cls_of_homotopic
  refine ⟨{ toFun := w,continuous_toFun := ?_,map_zero_left := ?_,map_one_left := ?_ }⟩
  · apply Path.continuous_uncurry_iff.mp
    change Continuous fun z : (I × U) × I =>
      k (u z.1.2 (spread z.1.1 z.2).1,u z.1.2 (spread z.1.1 z.2).2)
    unfold spread;fun_prop
  · intro x
    apply Path.ext
    funext t
    change k (u x (spread 0 t).1,u x (spread 0 t).2) = k (u x t,u x t)
    simp [spread]
  · intro x
    apply Path.ext
    funext t
    change k (u x (spread 1 t).1,u x (spread 1 t).2) =
      ((along u (col k) h x).trans (along u (row k) h x)) t
    simp only [spread,blend_right,trans_eq]
    split
    · rw [late_empty ‹_›,Path.source]
      rfl
    · rw [early_full (le_of_not_ge ‹_›),Path.target]
      rfl

theorem diagonal_zero
    (p : ∀ x, k (x,A.pt) = E.pt) (q : ∀ y, k (A.pt,y) = E.pt) :
    cls (along u (diag k) (p _)) = 1 := by
  have P : along u (col k) (p _) = unit _ E :=
    ContinuousMap.ext fun _ => Path.ext (funext fun _ => p _)
  have Q : along u (row k) (p _) = unit _ E :=
    ContinuousMap.ext fun _ => Path.ext (funext fun _ => q _)
  rw [binary,P,Q,cls_unit,one_mul]

end Second

end Barratt.Cohen

end

/-! The two multiplications on double loops agree on classes in
the form needed for the power maps. -/
noncomputable section
namespace Barratt.Cohen

namespace Second
open Height LoopFam
open scoped unitInterval

variable {A D : Based} {U : Type} [TopologicalSpace U]
    (u : LoopFam U A)

def spin (f : LoopFam A.carrier D) (p : f A.pt = Path.refl D.pt) :
    LoopFam U (loops D) := along (E := loops D) u f p

theorem spin_unit : spin u (unit _ D) rfl = unit _ (loops D) := rfl

variable [LocallyCompactSpace A.carrier] (c : PointCollar A)

include c in
theorem spin_eq {f g : LoopFam A.carrier D}
    (p : f A.pt = Path.refl D.pt) (q : g A.pt = Path.refl D.pt) (e : cls f = cls g) :
    cls (spin u f p) = cls (spin u g q) :=
  cls_of_homotopic (along_rel (E := loops D) u p q ((point_iff c _ _ p q).mpr e))

include c in
theorem spin_mul {f g : LoopFam A.carrier D}
    (p : f A.pt = Path.refl D.pt) (q : g A.pt = Path.refl D.pt) :
    cls (spin u (mul f g) (mul_base p q)) = cls (spin u f p) * cls (spin u g q) := by
  let k : C(A.carrier × A.carrier,(loops D).carrier) :=
    ⟨fun z => (f z.1).trans (g z.2),by fun_prop⟩
  have P : k (A.pt,A.pt) = (loops D).pt := mul_base p q
  refine (binary (E := loops D) u k P).trans (congrArg₂ (· * ·) ?_ ?_)
  · change cls (spin u (D := D) (col k) P) = _
    apply spin_eq u c
    have e : col k = mul f (unit _ D) := by
      apply ContinuousMap.ext
      intro x
      exact congrArg (Path.trans (f x)) q
    rw [e,cls_mul,cls_unit,mul_one]
  · change cls (spin u (D := D) (row k) P) = _
    apply spin_eq u c
    have e : row k = mul (unit _ D) g := by
      apply ContinuousMap.ext
      intro x
      exact congrArg (fun r : Path D.pt D.pt => r.trans (g x)) p
    rw [e,cls_mul,cls_unit,one_mul]

def times (f : LoopFam A.carrier D) (n : ℕ) := (Double.powerMap D n).comp f

omit [LocallyCompactSpace A.carrier] in
theorem times_base {f : LoopFam A.carrier D} (h : f A.pt = Path.refl D.pt) (n : ℕ) :
    times f n A.pt = Path.refl D.pt :=
  (congrArg (Double.powerMap D n) h).trans (Double.power_at_base _ _)

include c in
theorem spin_pow {f : LoopFam A.carrier D} (p : f A.pt = Path.refl D.pt) (n : ℕ) :
    cls (spin u (times f n) (times_base p n)) = cls (spin u f p) ^ n := by
  induction n with
  | zero => rw [pow_zero];rfl
  | succ n ih =>
    rw [pow_succ,← ih]
    exact spin_mul u c (times_base p n) p

include c in
theorem spin_power {f : LoopFam A.carrier D} (p : f A.pt = Path.refl D.pt)
    {n : ℕ} (h : cls f ^ n = 1) : cls (spin u f p) ^ n = 1 := by
  rw [← spin_pow u c p n]
  refine (spin_eq u c (times_base p n) (g := unit _ D) rfl ?_).trans rfl
  exact (Double.power_family _ _).trans h

end Second

end Barratt.Cohen

end
