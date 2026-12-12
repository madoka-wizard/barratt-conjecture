import Barratt.AS.Orbit.Map
import Barratt.AS.ClearCone

/-! Reduction modulo two of products and their first possible
nonvanishing positive square. -/
noncomputable section
namespace Barratt.AS
attribute [local instance] Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2 upper_compact upper_t2

variable {A B : Based} {n m k : ℕ}

def Matches (u : Red A (ZMod 4) n) (v : Red A F₂ n) :=
  Null (coeff modTwo u.co - v.co)

theorem Matches.self (u : Red A (ZMod 4) n) : Matches u (Red.change modTwo u) :=
  Null.myself _

theorem TrivialBelow.congr {u v : Red A F₂ n} (h : TrivialBelow u k)
    (e : value v.co = value u.co) : TrivialBelow v k := by
  intro i hi hg
  rw [v.square_congr u e,h i hi hg]

theorem reduced_line (u : Red HP2 (ZMod 4) 4) :
    SqFour (Red.change modTwo u) (Red.pre UpperSlot.p (Red.change modTwo (upperProduct u))) := by
  refine ⟨plane_lower_squares _,?_⟩
  rw [Red.square_top]
  have e := (eq_value.mp (plane_square u)).coeff modTwo
  rw [coeff_sub,coeff_cup] at e
  exact eq_value.mpr e

theorem reduced_moore (u : Red Moore2 (ZMod 4) 1) :
    TrivialBelow (Red.change modTwo u) 5 := by
  intro i hi _
  rcases eq_or_lt_of_le (show 1 ≤ i from hi) with rfl|e
  · rw [Red.square_top,zero_value]
    exact exact_degree_one (Red.change modTwo u).dim u.closed (Null.myself _)
  · change value (sq 1 i _) = _
    rw [sq_unstable e,map_zero]

theorem last_squares (u : Red UpperSlot.U F₂ 8) : TrivialBelow u 5 := by
  intro i hi he
  rw [zero_value]
  have h : Count UpperSlot.U (8+i) 0 := by
    have e : delay 4 (delay 4 pointBits) (8+i) = 0 := by
      unfold delay pointBits
      split_ifs <;> omega
    exact e ▸ upper_cells.sizes (8+i)
  exact h.vanishes _ (u.square i).dim (u.square i).closed

variable [CompactSpace A.carrier] [T2Space A.carrier]
  [CompactSpace B.carrier] [T2Space B.carrier]
  {u : Red A (ZMod 4) n} {v : Red A F₂ n}
  {w : Red B (ZMod 4) m} {z : Red B F₂ m}

theorem Matches.sus (h : Matches u v) : Matches u.sus v.sus :=
  (Red.change_sus modTwo u).chain (Red.sus_congr _ _ h)

theorem Matches.susp (h : Matches u v) (j : ℕ) : Matches (u.susp j) (v.susp j) := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih.sus

theorem Matches.smash (h : Matches u v) (g : Matches w z) :
    Matches (u.smash w) (v.smash z) :=
  (Red.change_smash modTwo u w).chain (Red.smash_congr _ _ _ _ h g)

def Quiet (u : Red A (ZMod 4) n) := TrivialBelow (Red.change modTwo u) 5

theorem Quiet.susp (h : Quiet u) (j : ℕ) : Quiet (u.susp j) :=
  (TrivialBelow.susp h j).congr (Null.eq_value ((Matches.self u).susp j))

theorem Quiet.smash (h : Quiet u) (g : Quiet w) : Quiet (u.smash w) :=
  (TrivialBelow.smash h g).congr (Red.change_smash modTwo _ _).eq_value

end Barratt.AS
