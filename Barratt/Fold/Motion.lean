import Barratt.Fold.Point

/-! A common presentation of the source and target of the suspended
Moore attachment. Only the first factor changes. -/
noncomputable section
namespace Barratt.Fold

open scoped unitInterval
open Slot AS

abbrev Stage := (Fin 19 → I) × HP2.carrier
def expand (D : Based) := (D.smash HP2).susp 19

theorem V_compact : CompactSpace SigmaA.carrier := by
  letI := Samelson.A_compact
  exact A.sus_compact

theorem V_t2 : T2Space SigmaA.carrier := by
  letI := Samelson.A_compact
  letI := Samelson.A_t2
  exact A.sus_t2

variable (D : Based)

def wrap : C(D.carrier × Stage,(expand D).carrier) :=
  ⟨fun z => suspended (D.smash HP2) 19 (z.2.1,D.pair HP2 (z.1,z.2.2)),by fun_prop⟩

def exterior (a : Stage) : Prop := a.1 ∈ Cube.boundary (Fin 19) ∨ a.2 = HP2.pt

theorem wrap_base (a : Stage) : wrap D (D.pt,a) = (expand D).pt := by
  simp only [wrap,ContinuousMap.coe_mk,Based.pair_left,suspended_base]
  rfl

theorem wrap_ext (x : D.carrier) (a : Stage) (h : exterior a) :
    wrap D (x,a) = (expand D).pt := by
  rcases h with h|h
  · exact suspended_boundary _ 19 a.1 h _
  · simp only [wrap,ContinuousMap.coe_mk,h,Based.pair_right,suspended_base]
    rfl

theorem wrap_zero (x : D.carrier) (a : Stage) :
    wrap D (x,a) = (expand D).pt ↔ x = D.pt ∨ exterior a := by
  constructor
  · intro h
    rcases susp_zero (D.smash HP2) 19 a.1 (D.pair HP2 (x,a.2)) h with he|he
    · exact .inr (.inl he)
    · exact ((D.smash_eq_base_iff HP2 _ _).mp he).imp_right Or.inr
  · rintro (rfl|h)
    · exact wrap_base D _
    · exact wrap_ext D _ _ h

theorem wrap_collapse : Collapse (wrap D) (expand D).pt where
  onto z := by
    obtain ⟨⟨t,x⟩,rfl⟩ := (susp_collapse (D.smash HP2) 19).onto z
    obtain ⟨⟨y,h⟩,rfl⟩ := (smash_collapse D HP2).onto x
    exact ⟨(y,t,h),rfl⟩
  off := by
    rintro ⟨x,t,h⟩ ⟨y,u,k⟩ e
    rcases (susp_collapse (D.smash HP2) 19).off
        (t,D.pair HP2 (x,h)) (u,D.pair HP2 (y,k)) e with he|he
    · exact .inl he
    rcases Prod.mk.inj he with ⟨rfl,f⟩
    rcases (smash_collapse D HP2).off (x,h) (y,k) f with g|g
    · left
      change suspended (D.smash HP2) 19 (t,D.pair HP2 (x,h)) = _
      rw [g,suspended_base]
      rfl
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
      exact .inr rfl

theorem inc_wrap (x : Circle) (a : Stage) :
    inclusion.f (wrap S1 (x,a)) = wrap Moore2 (bottom.f x,a) :=
  suspended_natural (Based.smashRight bottom HP2) 19 a.1 (S1.pair HP2 (x,a.2))

end Barratt.Fold

end

/-! Twenty independent interval coordinates, including the circle angle. -/
noncomputable section
namespace Barratt.Fold

open scoped unitInterval
open Slot Topology

abbrev Axis := Option (Fin 19)
abbrev Times := Axis → I
abbrev Box := Times × HP2.carrier

def rest19 (t : Times) (i : Fin 19) := t (some i)
def chart : C(Box,SigmaA.carrier) :=
  ⟨fun z => wrap S1 (circle (z.1 none),rest19 z.1,z.2),by unfold rest19; fun_prop⟩

theorem chart_zero (t : Times) (x : HP2.carrier) :
    chart (t,x) = SigmaA.pt ↔ t ∈ Cube.boundary Axis ∨ x = HP2.pt := by
  change wrap S1 (circle (t none),rest19 t,x) = (expand S1).pt ↔ _
  rw [wrap_zero]
  constructor
  · rintro (h|⟨i,hi⟩|h)
    · obtain ⟨⟨⟩,he⟩ := (Chart.one_good.2.1 (fun _ => t none)).mp h
      exact .inl ⟨none,he⟩
    · exact .inl ⟨some i,hi⟩
    · exact .inr h
  · rintro (⟨_|i,h⟩|h)
    · exact .inl ((Chart.one_good.2.1 (fun _ => t none)).mpr ⟨(),h⟩)
    · exact .inr (.inl ⟨i,h⟩)
    · exact .inr (.inr h)

def times (u : I) (t : Fin 19 → I) : Times
  | none => u
  | some i => t i

theorem chart_collapse : AS.Collapse chart SigmaA.pt where
  onto z := by
    obtain ⟨⟨y,t,x⟩,rfl⟩ := (wrap_collapse S1).onto z
    obtain ⟨u,rfl⟩ := Chart.circle_surjective y
    exact ⟨(times u t,x),rfl⟩
  off := by
    rintro ⟨t,x⟩ ⟨s,y⟩ e
    by_cases h : chart (t,x) = SigmaA.pt
    · exact .inl h
    have eq := ((wrap_collapse S1).off (circle (t none),rest19 t,x)
      (circle (s none),rest19 s,y) e).resolve_left h
    obtain ⟨eq₁,eq₂⟩ := Prod.mk.inj eq
    obtain ⟨eq₃,eq₄⟩ := Prod.mk.inj eq₂
    refine .inr (Prod.ext ?_ eq₄)
    funext j
    cases j with
    | none =>
      exact congrFun (Chart.one_good.2.2 (fun _ => t none) (fun _ => s none) eq₁
        (fun h₀ => h ((wrap_zero S1 _ _).mpr (.inl h₀)))) ()
    | some i => exact congrFun eq₃ i

attribute [local instance] V_t2 HP2_compact

def down (f : C(Box,SigmaA.carrier))
    (hf : ∀ x, chart x = SigmaA.pt → f x = SigmaA.pt) : End SigmaA :=
  let u := chart_collapse.descendMap (D := SigmaA) (E := SigmaA) f hf
  ⟨u.f,u.base⟩

theorem down_eval (f : C(Box,SigmaA.carrier)) (h) (x : Box) :
    (down f h).val (chart x) = f x :=
  chart_collapse.descendMap_apply (D := SigmaA) (E := SigmaA) f h x

def descend (f : C(I × Box,SigmaA.carrier))
    (h : ∀ s x, chart x = SigmaA.pt → f (s,x) = SigmaA.pt) : C(I,End SigmaA) :=
  ⟨fun s => down (f.curry s) (h s), by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    have S := IsQuotientMap.of_surjective_continuous
      (f := fun z : I × Box => (z.1,chart z.2)) (by
        rintro ⟨s,x⟩
        obtain ⟨z,rfl⟩ := chart_collapse.onto x
        exact ⟨(s,z),rfl⟩) (by fun_prop)
    apply S.continuous_iff.mpr
    exact f.continuous.congr fun z => (down_eval (f.curry z.1) (h z.1) z.2).symm⟩

theorem descend_eval (f : C(I × Box,SigmaA.carrier)) (h) (s : I) (x : Box) :
    (descend f h s).val (chart x) = f (s,x) := down_eval _ _ _

end Barratt.Fold

end

/-! Move the two halves of one coordinate into the two diagonal
quadrants. The deformation leaves all other coordinates unchanged. -/
noncomputable section
namespace Barratt.Fold

open scoped unitInterval
open Function Overlap Slot

def half (t : I) := decide ((t : ℝ) ≤ 1/2)

theorem half_slide (t : I) : slide (half t) (t,1) = fold t := by
  simp only [half,slide,fold,ContinuousMap.coe_mk,decide_eq_true_eq,
    show ((1:I):ℝ) = 1 from rfl,one_mul]
  split <;> congr 1 <;> ring

theorem left_end (t : I) (h : half t = false) : slide true (t,1) = 1 := by
  have g : ¬ (t:ℝ) ≤ 1/2 := by simpa [half] using h
  simp only [slide,ContinuousMap.coe_mk,if_true,show ((1:I):ℝ) = 1 from rfl]
  exact Set.projIcc_of_right_le zero_le_one (by linarith)

theorem right_end (t : I) (h : half t = true) : slide false (t,1) = 0 := by
  have g : (t:ℝ) ≤ 1/2 := by simpa [half] using h
  simp only [slide,ContinuousMap.coe_mk,Bool.false_eq_true,if_false,show ((1:I):ℝ) = 1 from rfl]
  exact Set.projIcc_of_le_left zero_le_one (by linarith)

def bend (i j : Axis) (l : Bool) (s : I) (t : Times) : Times :=
  update (update t i (slide l (t i,1))) j (slide l (t j,s))

def move (i j : Axis) (s : I) (t : Times) := bend i j (half (t i)) s t

def twice (i : Axis) (t : Times) := update t i (fold (t i))

theorem move_start (i j : Axis) (e : i ≠ j) (t : Times) : move i j 0 t = twice i t := by
  unfold move bend twice
  rw [half_slide,slide_start,update_comm e,update_eq_self]

theorem bend_preserve (i j : Axis) (l : Bool) (s : I) (t : Times)
    (ht : t ∈ Cube.boundary Axis) : bend i j l s t ∈ Cube.boundary Axis := by
  obtain ⟨k,hk⟩ := ht
  refine ⟨k,?_⟩
  by_cases a : k = j
  · subst k
    rcases hk with h|h <;> simp [bend,h,slide_zero,slide_one]
  rw [bend,update_of_ne a]
  by_cases b : k = i
  · subst k
    rcases hk with h|h <;> simp [h,slide_zero,slide_one]
  rw [update_of_ne b]
  exact hk

theorem move_preserve (i j : Axis) (s : I) (t : Times)
    (ht : t ∈ Cube.boundary Axis) : move i j s t ∈ Cube.boundary Axis :=
  bend_preserve _ _ _ _ _ ht

theorem move_comm (i j k : Axis) (hi : k ≠ i) (hj : k ≠ j) (s : I) (t : Times) :
    move i j s (twice k t) = twice k (move i j s t) := by
  simp only [move,bend,twice,update_of_ne hi,update_of_ne hj,update_of_ne hi.symm,
    update_of_ne hj.symm]
  rw [update_comm hi,update_comm hj]

theorem move_side (i j : Axis) (t : Times) (h : half (t i) ≠ half (t j)) :
    move i j 1 t ∈ Cube.boundary Axis := by
  refine ⟨j,?_⟩
  rw [move,bend,update_self]
  cases h₁ : half (t i) <;> cases h₂ : half (t j)
  · exact (h (h₁.trans h₂.symm)).elim
  · exact .inl (right_end _ h₂)
  · exact .inr (left_end _ h₂)
  · exact (h (h₁.trans h₂.symm)).elim

theorem move_agree (i j : Axis) (e : i ≠ j) (t : Times) (x : HP2.carrier) :
    chart (move i j 1 t,x) = chart (move j i 1 t,x) := by
  by_cases h : half (t i) = half (t j)
  · rw [move,move,h,bend,bend,update_comm e]
  · exact ((chart_zero _ _).mpr (.inl (move_side _ _ _ h))).trans
      ((chart_zero _ _).mpr (.inl (move_side _ _ _ (Ne.symm h)))).symm

end Barratt.Fold

end

/-! Continuity on the quotient at the seam of a doubled coordinate. -/
noncomputable section
namespace Barratt.Fold

open scoped unitInterval
open Function Overlap Slot

variable (i j : Axis) (e : i ≠ j)

theorem bend_cont (l : Bool) :
    Continuous (fun z : I × Box => bend i j l z.1 z.2.1) := by
  apply continuous_pi
  intro k
  by_cases a : k = j
  · subst k
    simp only [bend,update_self]
    fun_prop
  simp only [bend,update_of_ne a]
  by_cases b : k = i
  · subst k
    simp only [update_self]
    fun_prop
  simp only [update_of_ne b]
  fun_prop

theorem bend_mid (t : Times) (x : HP2.carrier) (s : I) (l : Bool) (h : (t i:ℝ) = 1/2)
    (e : i ≠ j) : chart (bend i j l s t,x) = SigmaA.pt := by
  apply (chart_zero _ _).mpr
  refine .inl ⟨i,?_⟩
  rw [bend,update_of_ne e,update_self]
  cases l
  · left
    simp only [slide,ContinuousMap.coe_mk,Bool.false_eq_true,if_false,show ((1:I):ℝ) = 1 from rfl]
    exact Set.projIcc_of_le_left zero_le_one (by linarith)
  · right
    simp only [slide,ContinuousMap.coe_mk,if_true,show ((1:I):ℝ) = 1 from rfl]
    exact Set.projIcc_of_right_le zero_le_one (by linarith)

include e in
theorem move_cont : Continuous (fun z : I × Box => chart (move i j z.1 z.2.1,z.2.2)) := by
  have C (l) : Continuous (fun z : I × Box => chart (bend i j l z.1 z.2.1,z.2.2)) :=
    chart.continuous.comp ((bend_cont i j l).prodMk continuous_snd.snd)
  have f : (fun z : I × Box => chart (move i j z.1 z.2.1,z.2.2)) =
      (fun z => if (z.2.1 i:ℝ) ≤ 1/2 then chart (bend i j true z.1 z.2.1,z.2.2)
          else chart (bend i j false z.1 z.2.1,z.2.2)) := by
    funext z
    unfold move half
    split
    · rename_i h; rw [decide_eq_true h]
    · rename_i h; rw [decide_eq_false h]
  rw [f]
  refine continuous_if_le (by fun_prop) continuous_const (C true).continuousOn
    (C false).continuousOn ?_
  intro z hz
  exact (bend_mid _ _ _ _ _ _ hz e).trans (bend_mid _ _ _ _ _ _ hz e).symm

def motion (e : i ≠ j) : C(I,End SigmaA) :=
  descend ⟨fun z => chart (move i j z.1 z.2.1,z.2.2),move_cont i j e⟩ (by
    rintro s ⟨t,x⟩ h
    exact (chart_zero _ _).mpr (((chart_zero t x).mp h).imp_left (move_preserve _ _ _ _)))

theorem motion_eval (e : i ≠ j) (s : I) (t : Times) (x : HP2.carrier) :
    (motion i j e s).val (chart (t,x)) = chart (move i j s t,x) :=
  descend_eval _ _ _ _

def other (i : Axis) : Axis := match i with
  | none => some 0
  | some _ => none

theorem ne_other : i ≠ other i := by cases i <;> simp [other]

def double (i : Axis) : End SigmaA := motion i (other i) (ne_other i) 0

theorem double_eval (t : Times) (x : HP2.carrier) :
    (double i).val (chart (t,x)) = chart (twice i t,x) := by
  rw [double,motion_eval,move_start _ _ (ne_other i)]

theorem hom_chart {f g : End SigmaA}
    (h : ∀ t x, f.val (chart (t,x)) = g.val (chart (t,x))) : f = g := by
  apply hom_ext
  intro z
  obtain ⟨⟨t,x⟩,rfl⟩ := chart_collapse.onto z
  exact h _ _

theorem motion_start (e : i ≠ j) : motion i j e 0 = double i := by
  apply hom_chart
  intro t x
  rw [motion_eval,double_eval,move_start i j e]

theorem motion_end (e : i ≠ j) : motion i j e 1 = motion j i e.symm 1 := by
  apply hom_chart
  intro t x
  rw [motion_eval,motion_eval,move_agree i j e]

end Barratt.Fold

end
