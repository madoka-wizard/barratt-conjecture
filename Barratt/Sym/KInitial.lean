import Barratt.Sym.Q.Eight

/-! Initial degrees of the cohomology of a representing object. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


namespace Index

theorem Valid.sum_nil {v : List ℕ} (h : Valid n v) (e : v.sum = 0) : v=[] := by
  cases v with
  | nil => rfl
  | cons i v =>
    have := h.1
    rw [List.sum_cons] at e
    omega

theorem Valid.sum_one {v : List ℕ} (h : Valid n v) (e : v.sum = 1) : v=[1] := by
  cases v with
  | nil => simp at e
  | cons i v =>
    have := h.1
    rw [List.sum_cons] at e
    rw [h.2.2.2.sum_nil (by omega),show i=1 by omega]

theorem two_add {u v w : Classes S} (e : u=0 ∨ u=w) (g : v=0 ∨ v=w) :
    u+v=0 ∨ u+v=w := by
  rcases e with rfl|rfl <;> rcases g with rfl|rfl <;> simp only [zero_add,add_zero,add_self] <;> simp

theorem initial {u : Op (K n)} (p : 0 < n) (h : Cycle n u) :
    cls u = 0 ∨ cls u = cls (fund n) := by
  refine induct_atoms (P := fun x => x = 0 ∨ x = cls (fund n)) (.inl rfl)
    (fun _ _ => two_add) ?_ (by omega) h
  intro v g e
  rw [g.sum_nil (by omega)]
  exact .inr rfl

theorem next {u : Op (K n)} (p : 1 < n) (h : Cycle (n+1) u) :
    cls u = 0 ∨ cls u = cls (square n 1 (fund n)) := by
  refine induct_atoms (P := fun x => x = 0 ∨ x = cls (square n 1 (fund n))) (.inl rfl)
    (fun _ _ => two_add) ?_ (by omega) h
  intro v g e
  rw [g.sum_one (by omega)]
  exact .inr rfl

theorem square_nonzero (p : 0 < i) (q : i ≤ n) : cls (square n i (fund n)) ≠ 0 :=
  atom_nonzero (n := n) (u := [i]) (by omega) ⟨p,by simp [first],q,.nil _⟩

end Index

end Barratt.Sym
