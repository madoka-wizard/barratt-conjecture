import Barratt.James.Coefficient

/-! On the relative source (ΣA) ∧ A³, the first letter is a Moore
top letter and the other three are Moore bottom letters. In degree
101 there are six possible words. The dual row of the Samelson map
at ccab selects exactly one of these six, with multiplicity one.
No assumption on the other five coefficients is needed. -/
namespace Barratt.James
open Letter

def bacc : Word := (b,a,c,c)

def relativeWords : List Word := words.filter fun w =>
  moore w.1 && !moore w.2.1 && !moore w.2.2.1 && !moore w.2.2.2 &&
    total (letters w) == 101

theorem relative_iff (w : Word) : w ∈ relativeWords ↔
    moore w.1 = true ∧ moore w.2.1 = false ∧ moore w.2.2.1 = false ∧
      moore w.2.2.2 = false ∧ total (letters w) = 101 := by
  simp [relativeWords,words_complete,and_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem six_relative : relativeWords =
    [(b,a,c,c),(b,c,a,c),(b,c,c,a),(d,a,a,c),(d,a,c,a),(d,c,a,a)] := by decide

def multiplicity (z w : Word) : Int :=
  ((bracket w.1 [w.2.1,w.2.2.1,w.2.2.2]).filter (· == letters z)).length

def relativeRow (z : Word) : List (Word × Int) :=
  relativeWords.filterMap fun w =>
    let k := multiplicity z w
    if k == 0 then none else some (w,k)

def relativeEval (u : Word → Int) (z : Word) : Int :=
  ((relativeRow z).map fun e => e.2 * u e.1).sum

theorem relative_ccab : relativeRow ccab = [(bacc,1)] := by
  rw [relativeRow,six_relative]
  decide

theorem read_bacc (u : Word → Int) : relativeEval u ccab = u bacc := by
  simp [relativeEval,relative_ccab]

end Barratt.James
