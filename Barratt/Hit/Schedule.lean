import Barratt.Hit.Score

/-! A parenthesized word records the actual subdivision of the traversal
interval. Reversing a word reverses the order and each individual arc. -/
noncomputable section
namespace Barratt.Hit
open LoopFam CubeMap Actual
open scoped unitInterval

structure Mark where
  id : Ix
  rev : Bool
  deriving Repr, DecidableEq

def direct (b : Bool) (t : I) := if b then unitInterval.symm t else t

def Mark.run (a : Mark) : Family := if a.rev then inv (stroke a.id) else stroke a.id

theorem Mark.apply (a : Mark) (x : Params) (t : I) :
    a.run x t = arc x a.id (direct a.rev t) := by
  unfold Mark.run direct
  split <;> exact stroke_arc _ _ _

inductive Tree where
  | leaf (a : Mark)
  | node (l r : Tree)

namespace Tree

def run : Tree → Family
  | leaf a => a.run
  | node l r => mul l.run r.run

def flip : Tree → Tree
  | leaf a => leaf ⟨a.id,!a.rev⟩
  | node l r => node r.flip l.flip

theorem run_flip (w : Tree) : w.flip.run = inv w.run := by
  induction w with
  | leaf a =>
    rcases a with ⟨i,_|_⟩
    · rfl
    · exact ContinuousMap.ext fun x => (Path.symm_symm (stroke i x)).symm
  | node l r h k =>
    rw [flip,run,k,h,run]
    exact ContinuousMap.ext fun _ => (Path.trans_symm _ _).symm

def bracket (a b : Tree) := node (node a b) (node b a).flip

theorem run_bracket (a b : Tree) : (bracket a b).run = comm a.run b.run := by
  rw [bracket,run,run_flip,run,run]; rfl

def count : Tree → ℕ
  | leaf _ => 1
  | node l r => l.count + r.count

def enumerate : Tree → ℕ → List (ℕ × Mark)
  | leaf a,n => [(n,a)]
  | node l r,n => l.enumerate n ++ r.enumerate (n+l.count)

def one (i : Ix) := leaf ⟨i,false⟩
def word := bracket (bracket (bracket (one 0) (one 1)) (one 2)) (one 3)

theorem word_run : word.run = rawMixed := by
  rw [word,run_bracket,run_bracket,run_bracket,raw_expr]
  rfl

theorem word_size : word.count = 22 := by decide

end Tree

def lo : C(I,I) := ⟨fun t => ⟨(t:ℝ)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩,
  by fun_prop⟩
def hi : C(I,I) := ⟨fun t => ⟨((t:ℝ)+1)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩,
  by fun_prop⟩

theorem lo_mono : Monotone lo := by
  intro t u e; change (t:ℝ) ≤ u at e; change (t:ℝ)/2 ≤ (u:ℝ)/2; linarith
theorem hi_mono : Monotone hi := by
  intro t u e
  change (t:ℝ) ≤ u at e; change ((t:ℝ)+1)/2 ≤ ((u:ℝ)+1)/2; linarith

theorem lo_hi (t u : I) : lo t ≤ hi u := by
  change (t:ℝ)/2 ≤ ((u:ℝ)+1)/2
  linarith [t.property.2,u.property.1]

theorem lo_early (t : I) (h : (t:ℝ) ≤ 1/2) : lo (early t) = t := by
  have r : 2*(t:ℝ) ∈ I := ⟨by linarith [t.property.1],by linarith⟩
  apply Subtype.ext
  change (↑(Set.projIcc 0 1 zero_le_one (2*(t:ℝ))) : ℝ) / 2 = t
  rw [Set.projIcc_of_mem zero_le_one r]
  change 2*(t:ℝ)/2 = t
  ring

theorem hi_late (t : I) (h : 1/2 ≤ (t:ℝ)) : hi (late t) = t := by
  have r : 2*(t:ℝ)-1 ∈ I := ⟨by linarith,by linarith [t.property.2]⟩
  apply Subtype.ext
  change ((↑(Set.projIcc 0 1 zero_le_one (2*(t:ℝ)-1)) : ℝ)+1)/2 = t
  rw [Set.projIcc_of_mem zero_le_one r]
  change (2*(t:ℝ)-1+1)/2 = t
  ring

theorem trans_lo (p q : Loop) (t : I) : p.trans q (lo t) = p t := by
  rw [trans_eq,if_pos (show (lo t : ℝ) ≤ 1/2 by
    change (t:ℝ)/2 ≤ 1/2; linarith [t.property.2])]
  have e : early (lo t) = t := by
    change Set.projIcc 0 1 zero_le_one (2*((t:ℝ)/2)) = t
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact Set.projIcc_of_mem _ t.property
  rw [e]

theorem trans_hi (p q : Loop) (t : I) : p.trans q (hi t) = q t := by
  rw [trans_eq]
  split
  · rename_i h
    rw [early_full (show 1/2 ≤ (hi t:ℝ) by
      change 1/2 ≤ ((t:ℝ)+1)/2; linarith [t.property.1])]
    have ht : t = 0 := by
      change ((t:ℝ)+1)/2 ≤ 1/2 at h
      exact Subtype.ext (show (t:ℝ) = 0 by linarith [t.property.1])
    rw [ht,Path.source,Path.target]
  · have e : late (hi t) = t := by
      change Set.projIcc 0 1 zero_le_one (2*(((t:ℝ)+1)/2)-1) = t
      rw [show 2*(((t:ℝ)+1)/2)-1 = t by ring]
      exact Set.projIcc_of_mem _ t.property
    rw [e]

end Barratt.Hit

end

/-! A certified list of all subintervals of the mixed commutator.
The ordinal labels determine traversal order even though durations
of different leaves need not agree. -/
noncomputable section
namespace Barratt.Hit
open Actual
open scoped unitInterval

structure Epoch where
  time : C(I,I)
  start : ∀ x, rawMixed x (time 0) = X.pt
  finish : ∀ x, rawMixed x (time 1) = X.pt

def Fits (w : Tree) (τ : C(I,I)) := ∀ x t, rawMixed x (τ t) = w.run x t

variable {w l r : Tree} {τ : C(I,I)}

def Fits.epoch (h : Fits w τ) : Epoch :=
  ⟨τ,fun x => (h x 0).trans (w.run x).source,fun x => (h x 1).trans (w.run x).target⟩

theorem Fits.left (h : Fits (.node l r) τ) : Fits l (τ.comp lo) :=
  fun x t => (h x _).trans (trans_lo (l.run x) (r.run x) t)

theorem Fits.right (h : Fits (.node l r) τ) : Fits r (τ.comp hi) :=
  fun x t => (h x _).trans (trans_hi (l.run x) (r.run x) t)

theorem fits_all : Fits Tree.word (ContinuousMap.id _) := by
  intro x t; rw [Tree.word_run]; rfl

structure Occ where
  num : ℕ
  mark : Mark
  zone : Epoch
  fit : Fits (.leaf mark) zone.time

def Occ.label (a : Occ) : ℕ × Mark := (a.num,a.mark)

def schedule : (w : Tree) → (τ : C(I,I)) → Fits w τ → ℕ → List Occ
  | .leaf a,_,h,n => [⟨n,a,h.epoch,h⟩]
  | .node l r,_,h,n => schedule l _ h.left n ++ schedule r _ h.right (n+l.count)

theorem labels (h : Fits w τ) (n : ℕ) :
    (schedule w τ h n).map Occ.label = w.enumerate n := by
  induction w generalizing τ n with
  | leaf => rfl
  | node l r a b => rw [schedule,List.map_append,a,b,Tree.enumerate]

theorem within {n : ℕ} {h : Fits w τ} {a : Occ} (ha : a ∈ schedule w τ h n) :
    (n ≤ a.num ∧ a.num < n+w.count) ∧ ∀ t, ∃ s, a.zone.time t = τ s := by
  induction w generalizing τ n with
  | leaf m =>
    rw [schedule,List.mem_singleton] at ha
    subst a
    exact ⟨⟨le_rfl,Nat.lt_succ_self _⟩,fun t => ⟨t,rfl⟩⟩
  | node l r il ir =>
    rw [schedule,List.mem_append] at ha
    rw [Tree.count]
    rcases ha with ha|ha
    · obtain ⟨h₁,h₂⟩ := il ha
      refine ⟨by omega,fun t => ?_⟩
      obtain ⟨s,e⟩ := h₂ t
      exact ⟨lo s,e⟩
    · obtain ⟨h₁,h₂⟩ := ir ha
      refine ⟨by omega,fun t => ?_⟩
      obtain ⟨s,e⟩ := h₂ t
      exact ⟨hi s,e⟩

theorem compare_num {n : ℕ} {h : Fits w τ} {a b : Occ} (hm : Monotone τ)
    (ha : a ∈ schedule w τ h n) (hb : b ∈ schedule w τ h n) (he : a.num ≤ b.num) :
    a = b ∨ (a.num < b.num ∧ ∀ s t, a.zone.time s ≤ b.zone.time t) := by
  induction w generalizing τ n with
  | leaf =>
    rw [schedule,List.mem_singleton] at ha hb
    exact .inl (ha.trans hb.symm)
  | node l r il ir =>
    rw [schedule,List.mem_append] at ha hb
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact il (τ := τ.comp lo) (hm.comp lo_mono) ha hb
    · have h₁ := within ha
      have h₂ := within hb
      refine .inr ⟨by omega,fun s t => ?_⟩
      obtain ⟨u,hu⟩ := h₁.2 s
      obtain ⟨v,hv⟩ := h₂.2 t
      rw [hu,hv]
      exact hm (lo_hi u v)
    · have h₁ := (within ha).1
      have h₂ := (within hb).1
      omega
    · exact ir (τ := τ.comp hi) (hm.comp hi_mono) ha hb

def allOcc := schedule _ _ fits_all 0

theorem all_labels : allOcc.map Occ.label = Tree.word.enumerate 0 := labels fits_all 0

theorem before {a b : Occ} (ha : a ∈ allOcc) (hb : b ∈ allOcc) (e : a.num < b.num)
    (s t : I) : a.zone.time s ≤ b.zone.time t := by
  rcases compare_num (τ := ContinuousMap.id I) monotone_id ha hb e.le with h|h
  · exact False.elim (e.ne (congrArg Occ.num h))
  · exact h.2 s t

theorem same {a b : Occ} (ha : a ∈ allOcc) (hb : b ∈ allOcc) (e : a.num = b.num) :
    a = b := by
  rcases compare_num (τ := ContinuousMap.id I) monotone_id ha hb e.le with h|h
  · exact h
  · exact False.elim (h.1.ne e)

end Barratt.Hit

end
