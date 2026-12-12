import Std

/-!
# The James coefficient

The finite calculation of §1 of the companion and Lemma 1 of the paper.
The coefficients are arbitrary integral lifts.  The hypotheses in
`Projection` and `Data` record *inputs* from topology.  No map of spaces,
spectral sequence or comparison between homology theories is postulated
globally.  In particular `coefficient` applies to any extension satisfying
the three displayed congruences, independently of the Samelson construction.
-/

namespace Barratt.James

inductive Letter where
  | a | b | c | d
  deriving DecidableEq, Repr

open Letter

def degree : Letter → Nat
  | a => 23
  | b => 24
  | c => 27
  | d => 28

abbrev Word := Letter × Letter × Letter × Letter

def letters (w : Word) : List Letter := [w.1, w.2.1, w.2.2.1, w.2.2.2]

def total (xs : List Letter) : Nat := (xs.map degree).sum

theorem degree_range (xs : List Letter) :
    23 * xs.length ≤ total xs ∧ total xs ≤ 28 * xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hx : 23 ≤ degree x ∧ degree x ≤ 28 := by cases x <;> decide
    simp only [total, List.length_cons, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem only_four (xs : List Letter) (lo : 101 ≤ total xs) (hi : total xs ≤ 102) :
    xs.length = 4 := by
  have := degree_range xs
  omega

def alphabet : List Letter := [a, b, c, d]

def words : List Word :=
  alphabet.flatMap fun i => alphabet.flatMap fun j =>
  alphabet.flatMap fun k => alphabet.map fun l => (i, j, k, l)

def topWords : List Word :=
  words.filter fun w => total (letters w) == 102

theorem letters_complete (x : Letter) : x ∈ alphabet := by cases x <;> decide

theorem words_complete (w : Word) : w ∈ words := by
  obtain ⟨i, j, k, l⟩ := w
  exact List.mem_flatMap.mpr ⟨i, letters_complete i,
    List.mem_flatMap.mpr ⟨j, letters_complete j,
      List.mem_flatMap.mpr ⟨k, letters_complete k,
        List.mem_map.mpr ⟨l, letters_complete l, rfl⟩⟩⟩⟩

theorem top_iff (w : Word) : w ∈ topWords ↔ total (letters w) = 102 := by
  simp [topWords, words_complete]

theorem top_complete (xs : List Letter) (hx : total xs = 102) :
    ∃ w ∈ topWords, letters w = xs := by
  have hlen := only_four xs (by omega) (by omega)
  match xs with
  | [i,j,k,l] => exact ⟨(i,j,k,l), (top_iff _).mpr hx, rfl⟩
  | [] | [_] | [_,_] | [_,_,_] | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen

set_option maxHeartbeats 800000 in
theorem top_nodup : topWords.Nodup := by decide

theorem top_count : topWords.length = 36 := by decide

def ccab : Word := (c, c, a, b)

theorem bottom_degree : total (letters ccab) = 101 := by decide

/-- Matrix row restricted to the homogeneous part of degree 102. -/
def row (test : Word → Int) : List (Word × Int) :=
  topWords.filterMap fun w =>
    let m := test w
    if m == 0 then none else some (w, m)

/-- Apply a row to an arbitrary top chain. -/
def evaluate (x : Word → Int) (test : Word → Int) : Int :=
  ((row test).map fun entry => entry.2 * x entry.1).sum

def sign (k : Nat) : Int := if k % 2 == 0 then 1 else -1

/-- The coefficient of `cab ⊗ d` in the reduced diagonal of a word.
Moving the selected letter to the right accounts for its Koszul sign. -/
def diagonal (w : Word) : Int :=
  let xs := letters w
  ((List.range 4).map fun i =>
    if xs[i]? == some d && xs.eraseIdx i == [c, a, b]
    then sign (degree d * total (xs.drop (i+1))) else 0).sum

/-- Integral cellular differential divided by four on one letter. -/
def lower : Letter → Option Letter
  | b => some a
  | d => some c
  | _ => none

/-- Coefficient of `ccab` in the signed derivation with values `lower`. -/
def bockstein (w : Word) : Int :=
  let xs := letters w
  (xs.mapIdx fun i x =>
    match lower x with
    | none => 0
    | some y =>
      if xs.set i y == letters ccab then sign (total (xs.take i)) else 0).sum

/-- Upper Moore cell. -/
def moore (x : Letter) : Bool := x == b || x == d

/-- Upper cell of the cone on the Hopf map. -/
def hopf (x : Letter) : Bool := x == c || x == d

/-- The first Hopf cell and the last two Moore cells are pinched.
The other two Moore slots are bottom cells on the edge. -/
def edge (w : Word) : Int :=
  if hopf w.1 && !moore w.1 && !moore w.2.1 && moore w.2.2.1 && moore w.2.2.2
  then 1 else 0

/-- Increasing pairs in lexicographic order, with slots numbered from zero. -/
def pairs : List (Nat × Nat) :=
  (List.range 4).flatMap fun i =>
    (List.range 4).filterMap fun j => if i < j then some (i,j) else none

/-- Only pairs of pairs using every input once survive in the projection. -/
def pairings : List (List Nat) :=
  pairs.flatMap fun (i,j) => pairs.filterMap fun (k,l) =>
    if i < k ∧ [i,j,k,l].Nodup then some [i,j,k,l] else none

theorem three_pairings :
    pairings = [[0, 1, 2, 3], [0, 2, 1, 3], [0, 3, 1, 2]] := by decide

/-- Read `cd | ab` before pinching the second letter in each pair.
Only the parity of this multiplicity will be used. -/
def project (w : Word) : Int :=
  ((pairings.filter fun indices =>
    indices.filterMap (fun i => (letters w)[i]?) == [c, d, a, b]).length : Nat)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem diagonal_row :
    row diagonal = [((c,a,b,d),1), ((c,a,d,b),1), ((c,d,a,b),1), ((d,c,a,b),1)] := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem bockstein_row :
    row bockstein = [((c,c,b,b),1), ((c,d,a,b),-1), ((d,c,a,b),1)] := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem edge_row :
    row edge = [((c,a,b,d),1), ((c,a,d,b),1), ((c,c,b,b),1)] := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem project_row :
    row project = [((c,a,b,d),1), ((c,a,d,b),1), ((c,d,a,b),1)] := by
  decide

/-- The geometric hypotheses needed for the coefficient formula of
the companion. The final congruence is written before division by four,
so that the attaching degree of the domain is visible. -/
structure Projection where
  top : Word → Int
  bottom : Word → Int
  primitive : evaluate top diagonal % 4 = 0
  edge_cycle : evaluate top edge % 4 = 0
  cellular : (4 * evaluate top bockstein - 8 * bottom ccab) % 16 = 0

/-- Every such extension has the same parity on the two indicated cells. -/
theorem coefficient (p : Projection) :
    evaluate p.top project % 2 = p.bottom ccab % 2 := by
  have hs := p.primitive
  have he := p.edge_cycle
  have hb := p.cellular
  simp [evaluate, diagonal_row, edge_row, bockstein_row, project_row] at hs he hb ⊢
  omega

/-! The bottom coefficient.  Work modulo two, where all the signs of the
two copies of the Hopf cone class and the iterated bracket disappear.
Multiplicities of repeated words must still be counted. -/

/-- Choose one upper slot from each of the pairs (1,3) and (2,4).
Slot one is on the upper Moore cell. -/
def phi : List Word :=
  [false, true].flatMap fun i => [false, true].map fun j =>
    (if i then d else b, if j then c else a, if i then a else c, if j then a else c)

theorem phi_degree : phi.all (fun w => total (letters w) == 101) = true := by decide

/-- The mod-two expansion of a left-normed bracket, with multiplicity. -/
def bracket {α : Type} (x : α) (tail : List α) : List (List α) :=
  tail.foldl (fun terms y =>
    terms.map (fun xs => xs ++ [y]) ++ terms.map (fun xs => y :: xs)) [[x]]

theorem only_reverse :
    ((bracket 1 [2,3,4]).filter (fun t => t.getLast? == some 1)) = [[4,3,2,1]] := by
  decide

/-- Keep the source word and the resulting word for each summand. -/
def expansion : List (Word × List Letter) :=
  phi.flatMap fun w =>
    (bracket w.1 [w.2.1, w.2.2.1, w.2.2.2]).map fun xs => (w,xs)

def hits (w : Word) : List (Word × List Letter) :=
  expansion.filter fun z => z.2 == letters w

theorem one_hit : hits ccab = [((b,a,c,c), [c,c,a,b])] := by decide

/-- The comparison on the bottom sphere is the mod-two equality from
`p* x̃ = L' Φ − λ`. The summand from `JA` is supported on words without b. -/
structure Data extends Projection where
  lam : Word → Int
  from_A : ∀ w, b ∈ letters w → lam w % 2 = 0
  comparison : ∀ w, total (letters w) = 101 →
    (bottom w - ((hits w).length : Int) + lam w) % 2 = 0

theorem bottom_odd (p : Data) : p.bottom ccab % 2 = 1 := by
  have h := p.comparison ccab bottom_degree
  have hz := p.from_A ccab (by decide)
  rw [one_hit] at h
  simp only [List.length_cons, List.length_nil] at h
  omega

/-- The bit obtained from the lexicographic projection. -/
def w12 (p : Data) : Nat := (evaluate p.top project % 2).toNat

theorem w12_eq_one (p : Data) : w12 p = 1 := by
  unfold w12
  rw [coefficient p.toProjection, bottom_odd]
  rfl

theorem odd (p : Data) : w12 p % 2 = 1 := by
  rw [w12_eq_one]

/-- A consistency check for the finite constraints alone. This is a
formal chain assignment and makes no assertion of geometric realizability. -/
theorem compatible : Nonempty Data := by
  refine ⟨{
    top := fun w => if w == (d,c,a,b) then 1 else if w == (c,d,a,b) then -1 else 0
    bottom := fun w => (hits w).length
    primitive := ?_
    edge_cycle := ?_
    cellular := ?_
    lam := fun _ => 0
    from_A := by intros; decide
    comparison := by intros; simp
  }⟩
  · rw [evaluate, diagonal_row]
    decide
  · rw [evaluate, edge_row]
    decide
  · rw [evaluate, bockstein_row, one_hit]
    decide

end Barratt.James
