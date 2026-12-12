import Barratt.AS.Cup.Props
import Mathlib.Data.ZMod.Basic

section

/-! Higher cup products on ordered vertex strings over the two
element field. At the first vertex the overlap either starts now
or starts later. This includes the empty-string convention. -/
namespace Barratt.AS

abbrev F₂ := ZMod 2

variable {X Y : Type}
variable (u v w : Co X F₂)

theorem neg_two : -u = u := funext fun _ => ZMod.neg_eq_self_mod_two _
theorem sub_two : u - v = u + v := by rw [sub_eq_add_neg,neg_two]
theorem twice_zero : u + u = 0 := by rw [← sub_two,sub_self]

def higher : ℕ → Co X F₂ → Co X F₂ → Co X F₂
  | 0, u, v, l => cup u v l
  | _+1, _, _, [] => 0
  | i+1, u, v, x::l =>
    higher i (front x v) (front x u) l + higher (i+1) (front x u) v l
termination_by _ _ _ l => l.length

@[simp] theorem higher_nil (i : ℕ) : higher i u v [] = 0 := by
  cases i <;> rw [higher]
  rfl

theorem higher_zero : higher 0 u v = cup u v := by funext l; rw [higher]

theorem higher_cons (i : ℕ) (x : X) (l : List X) :
    higher (i+1) u v (x::l) =
    higher i (front x v) (front x u) l + higher (i+1) (front x u) v l := by
  rw [higher]

theorem front_higher (i : ℕ) (x : X) :
    front x (higher (i+1) u v) =
    higher i (front x v) (front x u) + higher (i+1) (front x u) v :=
  funext fun _ => higher_cons _ _ _ _ _

theorem cup_right_add : cup u (v+w) = cup u v + cup u w := by
  funext l
  induction l generalizing u with
  | nil => rfl
  | cons x l ih =>
    rw [cup_cons,Pi.add_apply,ih,Pi.add_apply,Pi.add_apply,cup_cons,cup_cons,mul_add]; abel

theorem higher_add_both (i : ℕ) (l : List X) :
    higher i (u+v) w l = (higher i u w + higher i v w) l ∧
    higher i u (v+w) l = (higher i u v + higher i u w) l := by
  induction l generalizing i u v w with
  | nil => simp
  | cons x l ih =>
    cases i with
    | zero => simp only [higher_zero,cup_add,cup_right_add,and_self]
    | succ i =>
      have he (a b : Co X F₂) : front x (a+b) = front x a + front x b := rfl
      constructor
      · rw [higher_cons,he,(ih _ _ _ i).2,(ih _ _ _ (i+1)).1]
        simp only [Pi.add_apply,higher_cons]; abel
      · rw [higher_cons,he,(ih _ _ _ i).1,(ih _ _ _ (i+1)).2]
        simp only [Pi.add_apply,higher_cons]; abel

theorem higher_add (i : ℕ) : higher i (u+v) w = higher i u w + higher i v w :=
  funext fun l => (higher_add_both u v w i l).1

theorem higher_right_add (i : ℕ) : higher i u (v+w) = higher i u v + higher i u w :=
  funext fun l => (higher_add_both u v w i l).2

theorem zero_higher (i : ℕ) : higher i 0 v = 0 := by
  have h := higher_add 0 0 v i
  rwa [zero_add,twice_zero] at h

theorem higher_right_zero (i : ℕ) : higher i u 0 = 0 := by
  have h := higher_right_add u 0 0 i
  rwa [zero_add,twice_zero] at h

theorem pull_higher (i : ℕ) (f : Y → X) :
    pull f (higher i u v) = higher i (pull f u) (pull f v) := by
  funext l
  induction l generalizing i u v with
  | nil => simp
  | cons x l ih =>
    cases i with
    | zero => rw [higher_zero,higher_zero,pull_cup]
    | succ i =>
      rw [pull_apply,List.map_cons,higher_cons,higher_cons,front_pull,front_pull,
        ← ih,← ih]; rfl

end Barratt.AS

end

section

/-! Length bounds, instability and the top overlap. -/
namespace Barratt.AS

variable {X : Type}
variable {u v : Co X F₂} {l : List X} {n m i : ℕ}

theorem too_short (u v : Co X F₂) (i : ℕ) (h : l.length ≤ i) :
    higher i u v l = 0 := by
  induction l generalizing i u v with
  | nil => exact higher_nil _ _ _
  | cons x l ih =>
    rw [List.length_cons] at h
    cases i with
    | zero => omega
    | succ i => rw [higher_cons,ih _ _ i (by omega),ih _ _ (i+1) (by omega),add_zero]

theorem saturated (u v : Co X F₂) (i : ℕ) (h : l.length = i+1) :
    higher i u v l = u l * v l := by
  induction l generalizing i u v with
  | nil => simp at h
  | cons x l ih =>
    rw [List.length_cons,Nat.succ.injEq] at h
    cases i with
    | zero =>
      rw [List.eq_nil_of_length_eq_zero h,higher_zero,cup_cons,cup_nil,add_zero]
    | succ i =>
      rw [higher_cons,too_short _ _ (i+1) h.le,add_zero,ih _ _ i h,mul_comm]
      rfl

theorem at_zero_left (u v : Co X F₂) (hu : Len 0 u) (i : ℕ) : higher i u v = 0 := by
  funext l
  cases l with
  | nil => exact higher_nil _ _ _
  | cons x l =>
    have e : front x u = 0 := funext fun l => hu _ (by simp)
    cases i with
    | zero => rw [higher_zero,cup_cons,e,hu _ (by simp),zero_mul,zero_cup]; simp
    | succ i => rw [higher_cons,e,higher_right_zero,zero_higher]; simp

theorem at_zero_right (u v : Co X F₂) (hv : Len 0 v) (i : ℕ) : higher i u v = 0 := by
  funext l
  induction l generalizing i u with
  | nil => exact higher_nil _ _ _
  | cons x l ih =>
    have e : front x v = 0 := funext fun l => hv _ (by simp)
    cases i with
    | zero =>
      have f := ih (front x u) 0
      rw [higher_zero] at f
      rw [higher_zero,cup_cons,hv _ (by simp),mul_zero,zero_add]; exact f
    | succ i => rw [higher_cons,e,zero_higher,Pi.zero_apply,zero_add]; exact ih _ _

theorem higher_support (hu : Len n u) (hv : Len m v) (h : higher i u v l ≠ 0) :
    i < n ∧ i < m ∧ l.length + i + 1 = n + m := by
  induction l generalizing i n m u v with
  | nil => exact (h (higher_nil _ _ _)).elim
  | cons x l ih =>
    rw [List.length_cons]
    cases n with
    | zero => rw [at_zero_left _ _ hu] at h; exact (h rfl).elim
    | succ n =>
      cases m with
      | zero => rw [at_zero_right _ _ hv] at h; exact (h rfl).elim
      | succ m =>
        cases i with
        | zero =>
          rw [higher_zero] at h
          have e : (x::l).length = n+m+1 := by
            by_contra he; exact h (cup_len_aux n m hu hv _ he)
          simp only [List.length_cons] at e
          omega
        | succ i =>
          rw [higher_cons] at h
          by_cases e : higher i (front x v) (front x u) l = 0
          · rw [e,zero_add] at h
            have := ih (hu.front x) hv h
            omega
          · have := ih (hv.front x) (hu.front x) e
            omega

theorem higher_len (hu : Len (n+1) u) (hv : Len (m+1) v) (i : ℕ) :
    Len (n+m-i+1) (higher i u v) := by
  intro l hl
  by_contra h
  have := higher_support hu hv h
  omega

theorem higher_too_far (hu : Len (n+1) u) (hv : Len (m+1) v) (h : n < i ∨ m < i) :
    higher i u v = 0 := by
  funext l
  by_contra he
  have hp := higher_support hu hv he
  omega

theorem higher_top (hu : Len (n+1) u) : higher n u u = u := by
  funext l
  by_cases h : l.length = n+1
  · rw [saturated _ _ _ h]
    exact (by decide : ∀ a : F₂, a*a = a) _
  · rw [hu _ h]
    exact higher_len hu hu _ _ (by omega)

end Barratt.AS

end

section

/-! The differential identity for higher cup products, including
the augmentation terms at index zero. -/
namespace Barratt.AS

variable {X : Type}
variable (u v : Co X F₂)

def deltaCup (i : ℕ) (u v : Co X F₂) :=
  d (higher i u v) + higher i (d u) v + higher i u (d v)

theorem deltaCup_zero :
    deltaCup 0 u v = scale (u []) v + scale (v []) u := by
  unfold deltaCup
  simp only [higher_zero]
  funext l
  induction l generalizing u with
  | nil =>
    simp only [Pi.add_apply,scale_apply,d_nil,cup_nil]
    grind
  | cons x l ih =>
    have e := ih (front x u)
    clear ih
    simp only [Pi.add_apply,scale_apply,front_apply] at e
    simp only [Pi.add_apply,scale_apply,d_cons,front_cup,d_scale,d_add]
    rw [cup_cons (d u),cup_cons u (d v),front_d,sub_two,cup_add]
    simp only [Pi.add_apply,d_cons,d_nil,sub_zero]
    grind

theorem front_deltaCup (i : ℕ) (x : X) :
    front x (deltaCup (i+1) u v) =
      deltaCup i (front x v) (front x u) + deltaCup (i+1) (front x u) v +
        (higher i (front x v) u + higher i v (front x u)) := by
  have he (a b : Co X F₂) : front x (a+b) = front x a + front x b := rfl
  unfold deltaCup
  rw [he,he,front_d,front_higher,d_add,front_higher,front_higher,
    front_d,front_d]
  simp only [sub_two,higher_add,higher_right_add]
  funext l
  simp only [Pi.add_apply]; grind

theorem deltaCup_succ (i : ℕ) :
    deltaCup (i+1) u v = higher i u v + higher i v u := by
  funext l
  induction l generalizing i u v with
  | nil => simp [deltaCup]
  | cons x l ih =>
    change front x (deltaCup (i+1) u v) l = (front x (higher i u v) + front x (higher i v u)) l
    rw [front_deltaCup,Pi.add_apply,Pi.add_apply,ih]
    cases i with
    | zero =>
      simp only [deltaCup_zero,higher_zero,front_cup,Pi.add_apply,front_apply]
      clear ih
      grind
    | succ i =>
      rw [ih,front_higher,front_higher]
      clear ih
      simp only [Pi.add_apply]; grind

theorem d_higher (i : ℕ) : d (higher (i+1) u v) =
    higher i u v + higher i v u + higher (i+1) (d u) v + higher (i+1) u (d v) := by
  rw [← deltaCup_succ,deltaCup]
  funext l; simp only [Pi.add_apply]; grind

theorem d_low (hu : u [] = 0) (hv : v [] = 0) :
    d (higher 0 u v) = higher 0 (d u) v + higher 0 u (d v) := by
  have e := deltaCup_zero u v
  rw [hu,hv,scale_zero,scale_zero,zero_add,deltaCup,add_assoc] at e
  exact (eq_neg_of_add_eq_zero_left e).trans (neg_two _)

theorem d_square (i : ℕ) (hu : u [] = 0) :
    d (higher i u u) = higher i (d u) u + higher i u (d u) := by
  cases i with
  | zero => exact d_low u u hu hu
  | succ i => rw [d_higher,twice_zero,zero_add]

end Barratt.AS

end
