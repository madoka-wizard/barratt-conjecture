import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Abel

/-!
# Alexander–Spanier cochains

A simplex here is an ordered, nonempty string of vertices. We keep
all degrees together, with an explicit length predicate when needed.
The empty string is used for the augmented differential.
-/
namespace Barratt.AS

abbrev Co (X R : Type) := List X → R

variable {X Y Z R : Type}

def pull (f : X → Y) (u : Co Y R) : Co X R := fun l => u (l.map f)
def front (x : X) (u : Co X R) : Co X R := fun l => u (x :: l)

@[simp] theorem pull_apply (f : X → Y) (u : Co Y R) (l : List X) :
    pull f u l = u (l.map f) := rfl
@[simp] theorem front_apply (x : X) (u : Co X R) (l : List X) : front x u l = u (x :: l) := rfl

theorem pull_pull (f : X → Y) (g : Y → Z) (u : Co Z R) :
    pull f (pull g u) = pull (g ∘ f) u := by funext l; simp

@[simp] theorem pull_id (u : Co X R) : pull id u = u := by funext l; simp
theorem front_pull (f : X → Y) (u : Co Y R) (x : X) :
    front x (pull f u) = pull f (front (f x) u) := rfl

variable [AddCommGroup R]

/-- Length rather than dimension, so length zero corresponds to augmentation. -/
def Len (n : ℕ) (u : Co X R) : Prop := ∀ l, l.length ≠ n → u l = 0

def d (u : Co X R) : Co X R
  | [] => 0
  | x :: l => u l - d (front x u) l

@[simp] theorem d_nil (u : Co X R) : d u [] = 0 := rfl
theorem d_cons (u : Co X R) (x : X) (l : List X) :
    d u (x :: l) = u l - d (front x u) l := rfl

theorem front_d (u : Co X R) (x : X) : front x (d u) = u - d (front x u) := rfl

@[simp] theorem d_zero : d (0 : Co X R) = 0 := by
  funext l
  induction l with
  | nil => rfl
  | cons x l ih =>
    change (0:R) - d (0 : Co X R) l = 0
    rw [ih,Pi.zero_apply,sub_zero]

@[simp] theorem d_add (u v : Co X R) : d (u + v) = d u + d v := by
  funext l
  induction l generalizing u v with
  | nil => simp
  | cons x l ih =>
    change (u l + v l) - d (front x u + front x v) l =
      (u l - d (front x u) l) + (v l - d (front x v) l)
    rw [ih,Pi.add_apply]
    abel

@[simp] theorem d_sub (u v : Co X R) : d (u - v) = d u - d v := by
  apply eq_sub_iff_add_eq.mpr
  rw [← d_add,sub_add_cancel]

@[simp] theorem d_neg (u : Co X R) : d (-u) = -d u := by
  simpa only [d_zero,zero_sub] using d_sub (0 : Co X R) u

@[simp] theorem d_d (u : Co X R) : d (d u) = 0 := by
  funext l
  induction l generalizing u with
  | nil => rfl
  | cons x l ih => rw [d_cons,front_d,d_sub,Pi.sub_apply,ih]; simp

theorem d_pull (f : X → Y) (u : Co Y R) : d (pull f u) = pull f (d u) := by
  funext l
  induction l generalizing u with
  | nil => rfl
  | cons x l ih =>
    rw [d_cons,front_pull,ih]
    rfl

theorem d_congr {l : List X} {u v : Co X R}
    (h : ∀ s, (∀ x ∈ s, x ∈ l) → u s = v s) : d u l = d v l := by
  induction l generalizing u v with
  | nil => rfl
  | cons x l ih =>
    rw [d_cons,d_cons,h l (fun _ hx => List.mem_cons_of_mem _ hx)]
    congr 1
    apply ih
    intro s hs
    apply h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hs _ hy)

variable {u v : Co X R} {n : ℕ}

theorem Len.front (h : Len (n+1) u) (x : X) : Len n (AS.front x u) :=
  fun l hl => h _ (by simpa using hl)

theorem Len.zero (n : ℕ) : Len n (0 : Co X R) := fun _ _ => rfl

theorem Len.add (hu : Len n u) (hv : Len n v) : Len n (u + v) := by
  intro l hl
  simp [hu l hl,hv l hl]

theorem Len.sub (hu : Len n u) (hv : Len n v) : Len n (u - v) := by
  intro l hl
  simp [hu l hl,hv l hl]

theorem Len.pull {v : Co Y R} (h : Len n v) (f : X → Y) : Len n (AS.pull f v) :=
  fun l hl => h _ (by simpa using hl)

theorem Len.d (h : Len n u) : Len (n+1) (AS.d u) := by
  intro l
  induction l generalizing u n with
  | nil => exact fun _ => rfl
  | cons x l ih =>
    simp only [List.length_cons,ne_eq,Nat.add_right_cancel_iff]
    intro hl
    rw [d_cons,h _ hl]
    cases n with
    | zero =>
      have he : AS.front x u = 0 := funext fun l => h (x::l) (by simp)
      rw [he,d_zero]; simp
    | succ n => rw [ih (h.front x) hl,sub_zero]

end Barratt.AS
