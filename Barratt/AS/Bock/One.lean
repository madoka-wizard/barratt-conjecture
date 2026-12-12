import Barratt.AS.AltFaces
import Barratt.Hit.Edge

/-! The primary Bockstein for coefficients 2, 4, 2 is the first
Steenrod square. We compute both from the carries in the two sums
of faces of opposite parity. -/
noncomputable section
namespace Barratt.AS

def digit (x : F₂) : ZMod 4 := x.val
def twiceDigit : F₂ →+ ZMod 4 where
  toFun x := 2 * digit x
  map_zero' := by decide
  map_add' := by decide

theorem digit_carry : ∀ a b c e : F₂,
    digit a - (twiceDigit b + digit c - digit e) =
      twiceDigit (b + a*e) + digit (a+e) - digit c := by decide

theorem digit_low : ∀ a b c : F₂,
    digit a - (digit b - digit c) =
      twiceDigit (c*a) + digit (a+c) - digit b := by decide

variable {X : Type}
def bits (u : Co X F₂) : Co X (ZMod 4) := digit ∘ u
def twiceBits (u : Co X F₂) : Co X (ZMod 4) := twiceDigit ∘ u

theorem bits_front (x : X) (u : Co X F₂) : front x (bits u) = bits (front x u) := rfl
theorem bits_apply (u : Co X F₂) (l : List X) : bits u l = digit (u l) := rfl

variable {n : ℕ} {u : Co X F₂} {l : List X}

theorem d_bits (h : Len (n+2) u) (hl : l.length = n+3) :
    d (bits u) l = twiceDigit (higher n u u l) + digit (alt u l).1 - digit (alt u l).2 := by
  induction n generalizing u l with
  | zero =>
    obtain ⟨x,y,z,rfl⟩ : ∃ x y z, l = [x,y,z] := by
      rcases l with _|⟨x,_|⟨y,_|⟨z,_|⟨w,t⟩⟩⟩⟩ <;> simp only [List.length_cons,
        List.length_nil,Nat.succ.injEq,reduceCtorEq] at hl
      exact ⟨x,y,z,rfl⟩
    simp only [higher_zero,cup_cons,cup_nil,front_apply,h [x] (by simp),h [x,y,z] (by simp),
      alt,d_cons,d_nil,bits_apply,sub_zero,add_zero,zero_mul,zero_add]
    exact digit_low _ _ _
  | succ n ih =>
    rcases l with _|⟨x,l⟩
    · simp at hl
    rw [List.length_cons,Nat.succ.injEq] at hl
    rw [d_cons,bits_front,bits_apply,ih (h.front x) hl,higher_cons,
      (mixed_faces (h.front x) h hl).1,alt_cons]
    exact digit_carry _ _ _ _

variable [TopologicalSpace X]

theorem sq_one_bock (h : Len (n+2) u) (hc : Closed u) :
    Null (d (bits u) - twiceBits (sq (n+1) 1 u)) := by
  have hb : Len (n+2) (bits u) := fun s hs => by
    rw [bits_apply,h s hs]; exact (by decide : digit 0 = 0)
  have ht : Len (n+3) (twiceBits (sq (n+1) 1 u)) := fun s hs => by
    change twiceDigit _ = _
    rw [sq_len h 1 s hs,map_zero]
  intro x
  obtain ⟨S,hS,hs⟩ := hc x
  refine ⟨S,hS,fun l hl => ?_⟩
  by_cases e : l.length = n+3
  · have f := hs l hl
    rw [d_alt,sub_eq_zero] at f
    rw [Pi.sub_apply,d_bits h e,f,add_sub_cancel_right,sq,if_pos (by omega),Nat.add_sub_cancel,
      sub_eq_zero]; rfl
  · exact (hb.d.sub ht) l e

end Barratt.AS
