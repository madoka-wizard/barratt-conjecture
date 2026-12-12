import Barratt.AS.HigherProps

/-! A local cochain homotopy from the cup product to the signed
opposite product. It preserves supports in both variables. -/
namespace Barratt.AS
variable {X R : Type} [Ring R] {n : ℕ} {S : Set X} {u v : Co X R}

def insertFront (F : Co X R → Co X R → Co X R) (u v : Co X R) : Co X R
  | [] => 0
  | x :: l => F (front x u) v (x::l)

theorem insert_left {F : Co X R → Co X R → Co X R}
    (h : ∀ {a : Co X R}, Van S a → Van S (F a v)) (hu : Van S u) :
    Van S (insertFront F u v) := by
  rintro (_|⟨x,l⟩) hl
  · rfl
  · exact h (hu.front (hl x List.mem_cons_self)) _ hl

theorem insert_right {F : Co X R → Co X R → Co X R}
    (h : ∀ a, Van S (F a v)) (u : Co X R) : Van S (insertFront F u v) := by
  rintro (_|⟨x,l⟩) hl
  · rfl
  · exact h (front x u) _ hl

def residue : ℕ → Co X R → Co X R → Co X R
  | 0, u, v => commCup 0 u v
  | n+1, u, v => commCup (n+1) u v - d (insertFront (residue n) u v)

theorem residue_nil (n : ℕ) (u v : Co X R) : residue n u v [] = 0 := by
  cases n
  · exact commCup_nil _ _ _
  · rw [residue,Pi.sub_apply,commCup_nil,d_nil,sub_zero]

theorem d_residue (n : ℕ) (u v : Co X R) : d (residue n u v) = d (commCup n u v) := by
  cases n
  · rfl
  · rw [residue,d_sub,d_d,sub_zero]

theorem residue_sub (n : ℕ) (u w v : Co X R) :
    residue n (u-w) v = residue n u v - residue n w v := by
  induction n generalizing u w with
  | zero => exact commCup_sub _ _ _ _
  | succ n ih =>
    have e : insertFront (residue n) (u-w) v =
        insertFront (residue n) u v - insertFront (residue n) w v := by
      funext l
      cases l with
      | nil => exact (sub_self (0:R)).symm
      | cons x l =>
        rw [insertFront,show front x (u-w) = front x u - front x w from rfl,ih]
        rfl
    rw [residue,residue,residue,commCup_sub,e,d_sub,sub_sub_sub_comm]

theorem residue_left (h : Van S u) (n : ℕ) (v : Co X R) : Van S (residue n u v) := by
  induction n generalizing u with
  | zero => exact h.comm_left _ _
  | succ n ih => exact (h.comm_left _ _).sub (insert_left ih h).d

theorem residue_right (h : Van S v) (n : ℕ) (u : Co X R) : Van S (residue n u v) := by
  induction n generalizing u with
  | zero => exact h.comm_right _ _
  | succ n ih => exact (h.comm_right _ _).sub (insert_right ih u).d

end Barratt.AS

namespace Barratt.AS

variable {X R : Type} [CommRing R] {n m : ℕ} {S : Set X} {u v : Co X R}

theorem insert_eq (_hu : Len (n+1) u)
    (ih : ∀ x ∈ S, Van S (residue n (d (front x u)) v)) :
    Van S (insertFront (residue n) (d u) v - residue n u v) := by
  rintro (_|⟨x,l⟩) hl
  · rw [Pi.sub_apply,residue_nil,insertFront,sub_zero]
  · rw [Pi.sub_apply,insertFront,front_d,residue_sub,Pi.sub_apply,
      ih x (hl x List.mem_cons_self) _ hl,sub_zero,sub_self]

theorem insert_eq_all (hu : Len (n+1) u) (hv : v [] = 0) (h : Van S (d v)) :
    Van S (insertFront (residue n) (d u) v - residue n u v) := by
  induction n generalizing u with
  | zero =>
    apply insert_eq hu
    intro x _
    rw [hu.d_front_zero,residue,commCup_const]
    exact Van.zero _
  | succ n ih =>
    apply insert_eq hu
    intro x _
    have e := (ih (hu.front x)).d
    rw [d_sub,d_residue] at e
    rw [residue]
    have a := (commCup_d n (hu.front x).nil hv h).sub e
    rwa [sub_sub_sub_cancel_right] at a

theorem residue_vanish (hu : Len (n+1) u) (hv : v [] = 0)
    (h : Van S (d u)) (k : Van S (d v)) : Van S (residue n u v) := by
  have he := insert_eq_all hu hv k
  have e := (insert_left (fun hw => residue_left hw n v) h).sub he
  rwa [sub_sub_cancel] at e

def interchange (n : ℕ) (u v : Co X R) : Co X R := insertFront (residue n) u v

variable [TopologicalSpace X]

theorem commute_cup (hu : Len (n+2) u) (h : Closed u) (k : Closed v) (hv : v [] = 0) :
    Null (commCup (n+1) u v - d (interchange n u v)) := by
  intro x
  obtain ⟨S,hS,hs⟩ := h x
  obtain ⟨T,hT,ht⟩ := k x
  exact ⟨S ∩ T,Filter.inter_mem hS hT,
    residue_vanish hu hv (hs.mono Set.inter_subset_left) (ht.mono Set.inter_subset_right)⟩

theorem Germ.inter_left {x : X} (h : Germ x u) (n : ℕ) (v : Co X R) :
    Germ x (interchange n u v) := by
  obtain ⟨S,hS,hs⟩ := h
  exact ⟨S,hS,insert_left (fun hw => residue_left hw n v) hs⟩

theorem Germ.inter_right {x : X} (h : Germ x v) (n : ℕ) (u : Co X R) :
    Germ x (interchange n u v) := by
  obtain ⟨S,hS,hs⟩ := h
  exact ⟨S,hS,insert_right (residue_right hs n) u⟩

end Barratt.AS
