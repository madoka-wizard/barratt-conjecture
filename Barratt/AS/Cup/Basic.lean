import Barratt.AS.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.GroupWithZero.Pi

/-! The Alexander–Whitney product on homogeneous or mixed cochains.
The sign and the augmentation correction in the Leibniz rule are explicit. -/
namespace Barratt.AS
variable {X Y R : Type} [Ring R]

def twist (u : Co X R) : Co X R
  | [] => -u []
  | x :: l => -twist (front x u) l

def scale (a : R) (u : Co X R) : Co X R := fun l => a * u l

def cup (u v : Co X R) : Co X R
  | [] => 0
  | x :: l => u [x] * v (x::l) + cup (front x u) v l

variable (u v w : Co X R)

@[simp] theorem cup_nil : cup u v [] = 0 := rfl
theorem cup_cons (x : X) (l : List X) :
    cup u v (x::l) = u [x] * v (x::l) + cup (front x u) v l := rfl

theorem front_cup (x : X) :
    front x (cup u v) = scale (u [x]) (front x v) + cup (front x u) v := rfl
theorem front_twist (x : X) : front x (twist u) = -twist (front x u) := rfl
@[simp] theorem twist_one (x : X) : twist u [x] = u [x] := neg_neg _

@[simp] theorem scale_apply (a : R) (l : List X) : scale a u l = a * u l := rfl

@[simp] theorem d_scale (a : R) : d (scale a u) = scale a (d u) := by
  funext l
  induction l generalizing u with
  | nil => simp
  | cons x l ih =>
    have e : front x (scale a u) = scale a (front x u) := rfl
    rw [d_cons,e,ih,scale_apply,scale_apply,scale_apply,d_cons,mul_sub]

@[simp] theorem cup_sub (u v w : Co X R) : cup (u-v) w = cup u w - cup v w := by
  funext l
  induction l generalizing u v with
  | nil => simp
  | cons x l ih =>
    have e : front x (u-v) = front x u - front x v := rfl
    rw [cup_cons,e,ih,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,cup_cons,cup_cons,sub_mul]
    abel

@[simp] theorem cup_zero : cup u 0 = 0 := by
  funext l
  induction l generalizing u with
  | nil => rfl
  | cons x l ih => simp [cup_cons,ih]

@[simp] theorem zero_cup : cup 0 u = 0 := by
  simpa only [sub_self] using cup_sub u u u

@[simp] theorem cup_neg : cup (-u) v = -cup u v := by
  simpa only [zero_cup,zero_sub] using cup_sub 0 u v

theorem pull_cup (f : Y → X) : pull f (cup u v) = cup (pull f u) (pull f v) := by
  funext l
  induction l generalizing u with
  | nil => rfl
  | cons x l ih =>
    rw [pull_apply,List.map_cons,cup_cons,cup_cons,front_pull,← ih]
    rfl

theorem d_cup (hv : v [] = 0) : d (cup u v) =
    cup (d u) v + cup (twist u) (d v) - scale (u []) v := by
  funext l
  induction l generalizing u with
  | nil => simp [hv]
  | cons x l ih =>
    rw [d_cons,front_cup,d_add,d_scale,Pi.add_apply,ih]
    simp only [Pi.sub_apply,Pi.add_apply]
    rw [cup_cons (d u),cup_cons (twist u),
      front_d,front_twist,cup_sub,cup_neg,twist_one,d_cons,d_cons]
    simp only [d_nil,Pi.sub_apply,Pi.neg_apply,scale_apply,front_apply,
      sub_zero,mul_sub]
    abel

theorem cup_congr {l : List X} {a b : Co X R}
    (hu : ∀ s, (∀ x ∈ s, x ∈ l) → u s = a s)
    (hv : ∀ s, (∀ x ∈ s, x ∈ l) → v s = b s) : cup u v l = cup a b l := by
  induction l generalizing u a with
  | nil => rfl
  | cons x l ih =>
    rw [cup_cons,cup_cons,hu [x] (by simp),hv (x::l) (fun _ hx => hx)]
    congr 1
    apply ih
    · intro s hs
      apply hu
      simp only [List.forall_mem_cons]
      exact ⟨List.mem_cons_self,fun y hy => List.mem_cons_of_mem _ (hs y hy)⟩
    · exact fun s hs => hv s fun y hy => List.mem_cons_of_mem _ (hs y hy)

end Barratt.AS
