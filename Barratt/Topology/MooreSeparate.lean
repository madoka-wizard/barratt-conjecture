import Barratt.Samelson.Overlap

/-! Sliding a cube coordinate other than the attaching direction
commutes with every doubling and defines two compatible homotopies
on a reduced Moore domain. -/
noncomputable section
namespace Barratt.CubeMap.Slide
open Function Overlap
open scoped unitInterval

variable {N : Type} [DecidableEq N] [Nonempty N] {D : Based}
variable (j : N) (b : Bool)

def turn (s : I) (y : N → I) := update y j (slide b (y j,s))

omit [Nonempty N] in
theorem turn_cont : Continuous (fun p : (N → I) × I => turn j b p.2 p.1) := by
  apply continuous_pi
  intro i
  by_cases e : i = j <;> simp only [turn,e,update_self] <;> fun_prop

omit [Nonempty N] in
theorem start (y : N → I) : turn j b 0 y = y := by simp [turn,slide_start]

omit [Nonempty N] in
theorem preserves (s : I) (y : N → I) (h : y ∈ Cube.boundary N) :
    turn j b s y ∈ Cube.boundary N := by
  obtain ⟨i,hi⟩ := h
  refine ⟨i,?_⟩
  by_cases e : i = j
  · subst i
    rcases hi with h|h <;> simp [turn,h,slide_zero,slide_one]
  · simpa only [turn,update_of_ne e] using hi

omit [Nonempty N] in
theorem halves (y : N → I) :
    turn j true 1 y ∈ Cube.boundary N ∨ turn j false 1 y ∈ Cube.boundary N := by
  rcases separate (y j) with h|h
  · exact .inl ⟨j,.inr (by simp [turn,h])⟩
  · exact .inr ⟨j,.inl (by simp [turn,h])⟩

def low : C((sphere N).carrier,C(I,(sphere N).carrier)) := by
  let f : C((N → I) × I,(sphere N).carrier) :=
    ⟨fun p => universal (turn j b p.2 p.1),universal.val.continuous.comp (turn_cont j b)⟩
  have he (y : N → I) (hy : y ∈ Cube.boundary N) (s : I) :
      f.curry y s = (sphere N).pt := universal.property _ (preserves j b s y hy)
  exact ⟨Quot.lift f.curry (fun x y h => ContinuousMap.ext fun s =>
    (he x h.1 s).trans (he y h.2 s).symm),continuous_quot_lift _ f.curry.continuous⟩

theorem low_base (s : I) : low j b (sphere N).pt s = (sphere N).pt :=
  universal.property _ (preserves j b s (fun _ => 0) ⟨j,.inl rfl⟩)

variable {i : N} (k : ℕ)

theorem low_repeat (h : i ≠ j) (s : I) (y : N → I) :
    low j b (repeatDouble i k universal y) s = repeatDouble i k universal (turn j b s y) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    have e : turn j b s y i = y i := update_of_ne h _ _
    have c (t : I) : turn j b s (update y i t) = update (turn j b s y) i t := by
      funext a
      by_cases hi : a = i
      · subst a; simp [turn,h]
      by_cases hj : a = j
      · subst a; simp [turn,h.symm]
      simp [turn,hi,hj]
    simp only [repeatDouble,GenLoop.transAt,GenLoop.coe_copy,e]
    split <;> rw [ih,c]

def move (h : i ≠ j) : C((moore i k).carrier,C(I,(moore i k).carrier)) := by
  let a : C((sphere N).carrier × I,(moore i k).carrier) :=
    ⟨fun p => (lower i k).f (low j b p.1 p.2),by fun_prop⟩
  let c : C((I × (N → I)) × I,(moore i k).carrier) :=
    ⟨fun p => Quot.mk (Rel i k) (.inr (p.1.1,turn j b p.2 p.1.2)),
      continuous_quot_mk.comp (continuous_inr.comp
        ((continuous_fst.comp continuous_fst).prodMk ((turn_cont j b).comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))⟩
  refine ⟨Quot.lift (Sum.elim a.curry c.curry) ?_,
    continuous_quot_lift _ (a.curry.continuous.sumElim c.curry.continuous)⟩
  intro x y he
  apply ContinuousMap.ext
  intro s
  cases he with
  | attach z =>
    change Quot.mk (Rel i k) (.inr (0,turn j b s z)) =
      (lower i k).f (low j b (repeatDouble i k universal z) s)
    rw [low_repeat j b k h]; exact Quot.sound (.attach _)
  | tip z =>
    change Quot.mk (Rel i k) (.inr (1,turn j b s z)) = (lower i k).f (low j b (sphere N).pt s)
    rw [low_base]; exact Quot.sound (.tip _)
  | side t z hz =>
    change Quot.mk (Rel i k) (.inr (t,turn j b s z)) = (lower i k).f (low j b (sphere N).pt s)
    rw [low_base]; exact Quot.sound (.side _ _ (preserves j b s z hz))

def press (h : i ≠ j) (s : I) : (moore i k).Map (moore i k) where
  f := ⟨fun x => move j b k h x s,by fun_prop⟩
  base := congrArg (lower i k).f (low_base j b s)

theorem press_start (h : i ≠ j) (x : (moore i k).carrier) : (press j b k h 0).f x = x := by
  refine Quot.inductionOn x ?_
  rintro (z|⟨t,z⟩)
  · refine Quot.inductionOn z ?_
    intro y
    exact congrArg (fun w => (lower i k).f (universal w)) (start j b y)
  · exact congrArg (fun w => Quot.mk (Rel i k) (.inr (t,w))) (start j b z)

theorem press_end (h : i ≠ j) (x : (moore i k).carrier) :
    (press j true k h 1).f x = (moore i k).pt ∨
    (press j false k h 1).f x = (moore i k).pt := by
  refine Quot.inductionOn x ?_
  rintro (z|⟨t,z⟩)
  · refine Quot.inductionOn z ?_
    intro y
    rcases halves j y with e|e
    · exact .inl (congrArg (lower i k).f (universal.property _ e))
    · exact .inr (congrArg (lower i k).f (universal.property _ e))
  · rcases halves j z with e|e
    · exact .inl (Quot.sound (.side _ _ e))
    · exact .inr (Quot.sound (.side _ _ e))

end Barratt.CubeMap.Slide
