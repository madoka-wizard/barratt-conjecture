import Barratt.Topology.Smash
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A suspended slot and its Moore extension

The coordinate `none` parametrizes the circle. The remaining coordinates
parametrize the eighteen outer suspensions. The fourth power attaching map
agrees on representatives with two applications of cubical doubling.
-/

noncomputable section
namespace Barratt.Slot
open scoped unitInterval Real

abbrev T := Option (Fin 18)
def A := (S1.smash HP2).susp 18
def inc : A.Map Y := Based.suspMap (Based.smashRight bottom HP2) 18

def fold (t : I) : I :=
  if (t : ℝ) ≤ 1 / 2
  then Set.projIcc 0 1 zero_le_one (2 * (t : ℝ))
  else Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)

private theorem trans_same {N : Type} [DecidableEq N] {D : Based}
    (i : N) (g : CubeMap.Rep N D) (y : N → I) :
    GenLoop.transAt i g g y = g (Function.update y i (fold (y i))) := by
  simp only [GenLoop.transAt, GenLoop.coe_copy, fold]
  split <;> rfl

theorem repeatDouble_two {N : Type} [DecidableEq N] {D : Based}
    (i : N) (g : CubeMap.Rep N D) (y : N → I) :
    CubeMap.repeatDouble i 2 g y = g (Function.update y i (fold (fold (y i)))) := by
  change GenLoop.transAt i (GenLoop.transAt i g g) (GenLoop.transAt i g g) y = _
  rw [trans_same, trans_same, Function.update_self, Function.update_idem]

def circle : C(I, Circle) := ⟨fun t => Circle.exp (2 * π * (t : ℝ)), by fun_prop⟩

@[simp] theorem circle_zero : circle 0 = 1 := by simp [circle]
@[simp] theorem circle_one : circle 1 = 1 := by simp [circle]

theorem circle_fold (t : I) : circle (fold t) = circle t ^ 2 := by
  have hl := t.property.1
  have hr := t.property.2
  change Circle.exp (2 * π * (fold t : ℝ)) = Circle.exp (2 * π * (t : ℝ)) ^ 2
  rw [pow_two, ← Circle.exp_add]
  unfold fold
  split
  · rename_i h
    rw [Set.projIcc_of_mem zero_le_one (show 2 * (t : ℝ) ∈ Set.Icc (0:ℝ) 1 from
      ⟨by linarith, by linarith⟩)]
    congr 1
    dsimp
    ring
  · rename_i h
    rw [Set.projIcc_of_mem zero_le_one (show 2 * (t : ℝ) - 1 ∈ Set.Icc (0:ℝ) 1 from
      ⟨by linarith, by linarith⟩)]
    dsimp
    rw [show 2 * π * (2 * (t : ℝ) - 1) = 2 * π * t + 2 * π * t - 2 * π by ring,
      Circle.exp_sub, Circle.exp_two_pi, div_one]

theorem circle_four (t : I) : circle (fold (fold t)) = circle t ^ 4 := by
  rw [circle_fold, circle_fold, ← pow_mul]

/-- Iterating the meridian of the reduced suspension. -/
def suspended (D : Based) :
    (n : Nat) → C((Fin n → I) × D.carrier, (D.susp n).carrier)
  | 0 => ⟨Prod.snd,continuous_snd⟩
  | n+1 => ⟨fun p => (D.susp n).meridian
      (p.1 0, suspended D n (fun i => p.1 i.succ, p.2)), by fun_prop⟩

theorem suspended_base (D : Based) (n : Nat) (y : Fin n → I) :
    suspended D n (y,D.pt) = (D.susp n).pt := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (D.susp n).meridian_base _ _ (.inr (.inr (ih _)))

theorem suspended_boundary (D : Based) (n : Nat) (y : Fin n → I)
    (hy : y ∈ Cube.boundary (Fin n)) (x : D.carrier) :
    suspended D n (y,x) = (D.susp n).pt := by
  induction n with
  | zero => exact Fin.elim0 hy.choose
  | succ n ih =>
    obtain ⟨i,hi⟩ := hy
    cases i using Fin.cases with
    | zero =>
      exact (D.susp n).meridian_base _ _ (hi.imp_right Or.inl)
    | succ i =>
      exact (D.susp n).meridian_base _ _
        (.inr (.inr (ih (fun j => y j.succ) ⟨i,hi⟩)))

theorem suspended_natural {D E : Based} (u : D.Map E) (n : Nat) (y : Fin n → I)
    (x : D.carrier) :
    (Based.suspMap u n).f (suspended D n (y,x)) = suspended E n (y,u.f x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun z => (E.susp n).meridian (y 0,z)) (ih (fun i => y i.succ))

def coneCircle : C(I × I, Moore2.carrier) :=
  ⟨fun p => Quot.mk ConeRel (.inr (p.1, circle p.2)),
    continuous_quot_mk.comp (continuous_inr.comp (by fun_prop))⟩

theorem coneCircle_base (s t : I) (ht : t = 0 ∨ t = 1) :
    coneCircle (s,t) = Moore2.pt := by
  have he : circle t = 1 := by rcases ht with rfl | rfl <;> simp
  change Quot.mk ConeRel (.inr (s,circle t)) = _
  rw [he]
  exact Quot.sound (.base s)

theorem coneCircle_zero (t : I) :
    coneCircle (0,t) = bottom.f (circle (fold (fold t))) := by
  rw [circle_four]
  exact Quot.sound (.attach (circle t))

theorem coneCircle_one (t : I) : coneCircle (1,t) = Moore2.pt :=
  Quot.sound (.tip (circle t))

def rest (y : T → I) (i : Fin 18) : I := y (some i)

def arm : C((T → I) × HP2.carrier, A.carrier) :=
  ⟨fun p => suspended (S1.smash HP2) 18
    (rest p.1, S1.pair HP2 (circle (p.1 none),p.2)), by unfold rest; fun_prop⟩

def mixed : C((I × (T → I)) × HP2.carrier, Y.carrier) :=
  ⟨fun p => suspended (Moore2.smash HP2) 18
    (rest p.1.2, Moore2.pair HP2 (coneCircle (p.1.1,p.1.2 none),p.2)),
    by unfold rest; fun_prop⟩

theorem arm_base (y : T → I) : arm (y,HP2.pt) = A.pt := by
  simp only [arm, ContinuousMap.coe_mk, Based.pair_right, suspended_base]
  rfl

theorem mixed_base (s : I) (y : T → I) : mixed ((s,y),HP2.pt) = Y.pt := by
  simp only [mixed, ContinuousMap.coe_mk, Based.pair_right, suspended_base]
  rfl

theorem arm_boundary (y : T → I) (hy : y ∈ Cube.boundary T) (x : HP2.carrier) :
    arm (y,x) = A.pt := by
  simp only [arm, ContinuousMap.coe_mk]
  obtain ⟨i,hi⟩ := hy
  cases i with
  | none =>
    have he : circle (y none) = S1.pt := by
      change circle (y none) = 1
      rcases hi with h | h <;> rw [h] <;> simp
    rw [he, Based.pair_left, suspended_base]
    rfl
  | some i => exact suspended_boundary _ 18 (rest y) ⟨i,hi⟩ _

theorem mixed_boundary (s : I) (y : T → I) (hy : y ∈ Cube.boundary T) (x : HP2.carrier) :
    mixed ((s,y),x) = Y.pt := by
  simp only [mixed, ContinuousMap.coe_mk]
  obtain ⟨i,hi⟩ := hy
  cases i with
  | none =>
    rw [coneCircle_base s _ hi, Based.pair_left, suspended_base]
    rfl
  | some i => exact suspended_boundary _ 18 (rest y) ⟨i,hi⟩ _

theorem mixed_one (y : T → I) (x : HP2.carrier) : mixed ((1,y),x) = Y.pt := by
  simp only [mixed, ContinuousMap.coe_mk, coneCircle_one, Based.pair_left, suspended_base]
  rfl

theorem mixed_zero (y : T → I) (x : HP2.carrier) :
    mixed ((0,y),x) = inc.f (arm (Function.update y none (fold (fold (y none))), x)) := by
  have hr (t : I) : rest (Function.update y none t) = rest y := by
    funext j
    simp [rest]
  simp only [mixed, arm, ContinuousMap.coe_mk, coneCircle_zero, inc, hr, Function.update_self]
  rfl

end Barratt.Slot
