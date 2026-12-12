import Barratt.AS.Sq.Susp

/-! The two alternating sums of faces. At overlap one below
the top they determine the extra terms in the cup recursion. -/
namespace Barratt.AS

variable {X : Type}
def alt (u : Co X F₂) : List X → F₂ × F₂
  | [] => (0,0)
  | x::l => (u l + (alt (front x u) l).2,(alt (front x u) l).1)
termination_by l => l.length

theorem alt_cons (u : Co X F₂) (x : X) (l : List X) :
    alt u (x::l) = (u l + (alt (front x u) l).2,(alt (front x u) l).1) := by
  rw [alt]

theorem d_alt (u : Co X F₂) (l : List X) : d u l = (alt u l).1 - (alt u l).2 := by
  induction l generalizing u with
  | nil => rw [alt,d_nil]; simp
  | cons x l ih =>
    rw [d_cons,ih,alt_cons]
    dsimp; abel

variable {n : ℕ} {u v : Co X F₂} {l : List X}

theorem mixed_faces (hu : Len (n+1) u) (hv : Len (n+2) v) (hl : l.length = n+2) :
    higher n u v l = v l * (alt u l).2 ∧ higher n v u l = v l * (alt u l).1 := by
  induction n generalizing u v l with
  | zero =>
    obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp hl
    simp only [higher_zero,cup_cons,cup_nil,front_apply,hu [x,y] (by simp),hv [x] (by simp),
      alt,mul_zero,add_zero,zero_add,mul_comm,and_self]
  | succ n ih =>
    rcases l with _|⟨x,l⟩
    · simp at hl
    rw [List.length_cons,Nat.succ.injEq] at hl
    obtain ⟨a,b⟩ := ih (hu.front x) (hv.front x) hl
    rw [alt_cons,higher_cons,higher_cons,b,a,higher_too_far (hu.front x) hv (.inl
      (Nat.lt_succ_self _)),saturated _ _ (n+1) hl,front_apply,Pi.zero_apply,add_zero]
    exact ⟨rfl,by rw [mul_add,add_comm]⟩

end Barratt.AS
