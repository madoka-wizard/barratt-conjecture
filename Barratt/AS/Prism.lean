import Barratt.AS.Basic

/-! The cochain prism on two vertex maps. No continuity is needed for
the algebraic formula. -/
namespace Barratt.AS
variable {X Y Z R : Type} [AddCommGroup R]

def prism (f g : X → Y) (u : Co Y R) : Co X R
  | [] => 0
  | x :: l => u (f x :: g x :: l.map g) - prism f g (front (f x) u) l

variable (f g : X → Y) (u : Co Y R)

@[simp] theorem prism_nil : prism f g u [] = 0 := rfl
theorem prism_cons (x : X) (l : List X) : prism f g u (x::l) =
    u (f x :: g x :: l.map g) - prism f g (front (f x) u) l := rfl
theorem front_prism (x : X) : front x (prism f g u) =
    pull g (front (g x) (front (f x) u)) - prism f g (front (f x) u) := rfl

@[simp] theorem prism_zero : prism f g (0 : Co Y R) = 0 := by
  funext l
  induction l with
  | nil => rfl
  | cons x l ih =>
    change (0:R) - prism f g (0 : Co Y R) l = 0
    rw [ih,Pi.zero_apply,sub_zero]

@[simp] theorem prism_sub (v : Co Y R) : prism f g (u - v) = prism f g u - prism f g v := by
  funext l
  induction l generalizing u v with
  | nil => simp
  | cons x l ih =>
    rw [prism_cons,Pi.sub_apply,Pi.sub_apply,prism_cons,prism_cons]
    have h : front (f x) (u-v) = front (f x) u - front (f x) v := rfl
    rw [h,ih,Pi.sub_apply]
    abel

theorem prism_formula : d (prism f g u) + prism f g (d u) = pull g u - pull f u := by
  funext l
  induction l generalizing u with
  | nil => simp
  | cons x l ih =>
    rw [Pi.add_apply,Pi.sub_apply,d_cons,front_prism,d_sub,Pi.sub_apply,d_pull,
      prism_cons,front_d,prism_sub,Pi.sub_apply,d_cons,d_cons]
    have h := ih (front (f x) u)
    simp only [Pi.add_apply,Pi.sub_apply,pull_apply,front_apply] at h
    simp only [pull_apply,List.map_cons,front_apply]
    rw [eq_sub_iff_add_eq.mpr h]
    abel

theorem prism_pre (k : Z → X) : pull k (prism f g u) = prism (f ∘ k) (g ∘ k) u := by
  funext l
  induction l generalizing u with
  | nil => rfl
  | cons x l ih =>
    rw [pull_apply,List.map_cons,prism_cons,prism_cons,List.map_map]
    exact congrArg (_ - ·) (ih (front (f (k x)) u))

theorem prism_post (k : Y → Z) (v : Co Z R) :
    prism f g (pull k v) = prism (k ∘ f) (k ∘ g) v := by
  funext l
  induction l generalizing v with
  | nil => rfl
  | cons x l ih =>
    rw [prism_cons,front_pull,ih,prism_cons,pull_apply]
    simp

theorem prism_vanish {l : List X} {S : Set Y}
    (hu : ∀ t, (∀ y ∈ t, y ∈ S) → u t = 0)
    (hf : ∀ x ∈ l, f x ∈ S) (hg : ∀ x ∈ l, g x ∈ S) :
    prism f g u l = 0 := by
  induction l generalizing u with
  | nil => rfl
  | cons x l ih =>
    simp only [List.forall_mem_cons] at hf hg
    rw [prism_cons,hu _ ?_,ih (front (f x) u) ?_ hf.2 hg.2,sub_zero]
    · intro t ht
      exact hu (f x :: t) (List.forall_mem_cons.mpr ⟨hf.1,ht⟩)
    · simp [hf.1,hg.1]
      exact hg.2

theorem Len.prism {u : Co Y R} {n : ℕ} (h : Len (n+1) u) :
    Len n (AS.prism f g u) := by
  intro l
  induction l generalizing n u with
  | nil => exact fun _ => rfl
  | cons x l ih =>
    intro hl
    have hh : l.length + 1 ≠ n := hl
    rw [prism_cons,h _ (by simpa using hh)]
    cases n with
    | zero =>
      have hz : AS.prism f g (AS.front (f x) u) l = 0 := by
        clear hl hh
        clear ih
        induction l generalizing x with
        | nil => rfl
        | cons z l _ =>
          have he : AS.front (f z) (AS.front (f x) u) = 0 :=
            funext fun t => h (f x :: f z :: t) (by simp)
          rw [prism_cons,he,prism_zero,front_apply,h _ (by simp)]
          simp
      rw [hz,sub_zero]
    | succ n => rw [ih (h.front (f x)) (by simpa using hh),sub_zero]

end Barratt.AS
