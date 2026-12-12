import Barratt.Comparison.Target

/-!
# Adjacent lambda differentials at internal degree 105

This supplement verifies the outgoing differential on the target and
checks that the image of the incoming differential consists of cycles.
It does not depend on a spectral sequence comparison.
-/

namespace Barratt.Target

def basis₂ : List Term :=
  (Square.basisThrough 103).flatMap fun z =>
    (List.range (104 - z.degree)).filterMap fun i =>
      let j := 103 - z.degree - i
      if j ≤ 2*i then some ⟨z, i, j⟩ else none

theorem mem_basis₂ (t : Term) :
    t ∈ basis₂ ↔ t.z.Admissible ∧ t.z.degree + t.i + t.j = 103 ∧ t.j ≤ 2*t.i := by
  obtain ⟨z,i,j⟩ := t
  constructor
  · intro hm
    obtain ⟨x, hx, ht⟩ := List.mem_flatMap.mp hm
    obtain ⟨k, hk, h⟩ := List.mem_filterMap.mp ht
    have := List.mem_range.mp hk
    have ⟨ha, _⟩ := (Square.mem_basisThrough _ _).mp hx
    dsimp at h
    split at h <;> simp at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨ha, by dsimp; omega, by dsimp; omega⟩
  · rintro ⟨ha, hdeg, hadm⟩
    dsimp at hdeg hadm
    refine List.mem_flatMap.mpr ⟨z, (Square.mem_basisThrough _ _).mpr ⟨ha, by omega⟩, ?_⟩
    refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr (by omega), ?_⟩
    simp [show 103-z.degree-i = j by omega, hadm]

theorem central_count : basis₂.length = 59 := by decide +kernel

/-- Every incoming column is zero outside the listed basis. In particular
the restriction to this basis in `outgoingList` discards no terms. -/
private theorem all_supported :
    (Square.basisThrough 104).all (fun z =>
      (rawColumn z (104-z.degree)).all fun t => decide (t ∈ basis₂)) = true := by
  decide +kernel

theorem supported_column (x : Incoming) (t : Term) (ht : t ∉ basis₂) :
    column x.z x.i t = false := by
  have h := x.degree
  have hx : x.z ∈ Square.basisThrough 104 :=
    (Square.mem_basisThrough x.z 104).mpr ⟨x.valid, by omega⟩
  have hcol := List.all_eq_true.mp all_supported x.z hx
  have hi : 104 - x.z.degree = x.i := by omega
  rw [hi] at hcol
  have hn : t ∉ rawColumn x.z x.i :=
    fun hm => ht (of_decide_eq_true (List.all_eq_true.mp hcol t hm))
  change vector (rawColumn x.z x.i) t = false
  generalize rawColumn x.z x.i = l at hn ⊢
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at hn
    change (decide (a=t) ^^ vector l t) = false
    simp [Ne.symm hn.1, ih hn.2]

/-- In both reductions the weight j+2k decreases. -/
def reduceTriple : Nat → Nat → Nat → Nat → List (Nat × Nat × Nat)
  | 0, i, j, k => [(i,j,k)]
  | n+1, i, j, k =>
    if 2*i < j then
      (reducePair i j).flatMap fun p => reduceTriple n p.1 p.2 k
    else if 2*j < k then
      (reducePair j k).flatMap fun p => reduceTriple n i p.1 p.2
    else [(i,j,k)]

theorem reduceTriple_admissible {n i j k a b c : Nat} (hn : j+2*k ≤ n)
    (h : (a,b,c) ∈ reduceTriple n i j k) : b ≤ 2*a ∧ c ≤ 2*b ∧ a+b+c = i+j+k := by
  induction n generalizing i j k with
  | zero =>
    simp [reduceTriple] at h
    omega
  | succ n ih =>
    rw [reduceTriple] at h
    split at h
    · obtain ⟨⟨x,y⟩, hp, hx⟩ := List.mem_flatMap.mp h
      have hxy := reducePair_admissible hp
      have := ih (i := x) (j := y) (k := k) (by omega) hx
      omega
    · split at h
      · obtain ⟨⟨x,y⟩, hp, hx⟩ := List.mem_flatMap.mp h
        have hxy := reducePair_admissible hp
        have := ih (i := i) (j := x) (k := y) (by omega) hx
        omega
      · simp at h
        omega

abbrev Triple := Square.Term × Nat × Nat × Nat

def outgoingTerm (t : Term) : List Triple :=
  (rawOutgoing t).flatMap fun (z,i,j,k) =>
    (reduceTriple (j+2*k) i j k).map fun w => (z,w)

def outgoingList (v : Vec) : List Term → List Triple
  | [] => []
  | t :: ts => (if v t then outgoingTerm t else []) ++ outgoingList v ts

def parity (l : List Triple) (t : Triple) : Bool :=
  l.foldr (fun s acc => decide (s = t) ^^ acc) false

theorem parity_append (l l' : List Triple) (t : Triple) :
    parity (l ++ l') t = (parity l t ^^ parity l' t) := by
  induction l with
  | nil => exact (Bool.false_xor _).symm
  | cons a l ih =>
    simp only [parity, List.cons_append, List.foldr_cons, Bool.xor_assoc] at *
    rw [ih]

def IsCycle (v : Vec) : Prop := ∀ t, parity (outgoingList v basis₂) t = false

theorem outgoing_add (v w : Vec) (ts : List Term) (t : Triple) :
    parity (outgoingList (add v w) ts) t =
      (parity (outgoingList v ts) t ^^ parity (outgoingList w ts) t) := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    simp only [outgoingList, parity_append, ih, add]
    have hn : parity [] t = false := rfl
    by_cases hv : v a = true <;> by_cases hw : w a = true <;>
      simp [hv, hw, hn, Bool.xor_left_comm, Bool.xor_comm]

def evenCoefficients (l : List Triple) : Bool :=
  l.all (fun t => !parity l t)

theorem parity_nonmember {l : List Triple} {t : Triple} (h : t ∉ l) : parity l t = false := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at h
    have ha := Ne.symm h.1
    change (decide (a=t) ^^ parity l t) = false
    simp [ha, ih h.2]

theorem cycle_of_test {v : Vec} (h : evenCoefficients (outgoingList v basis₂) = true) :
    IsCycle v := by
  intro t
  by_cases ht : t ∈ outgoingList v basis₂
  · simpa only [Bool.not_eq_true'] using List.all_eq_true.mp h t ht
  · exact parity_nonmember ht

theorem target_isCycle : IsCycle target := by
  apply cycle_of_test
  decide +kernel

theorem all_columns_cycles :
    (Square.basisThrough 104).all (fun z =>
      evenCoefficients (outgoingList (column z (104-z.degree)) basis₂)) = true := by
  decide +kernel

theorem column_isCycle (x : Incoming) : IsCycle (column x.z x.i) := by
  have h := x.degree
  have hx : x.z ∈ Square.basisThrough 104 :=
    (Square.mem_basisThrough x.z 104).mpr ⟨x.valid, by omega⟩
  have hcol := List.all_eq_true.mp all_columns_cycles x.z hx
  have hi : 104 - x.z.degree = x.i := by omega
  apply cycle_of_test
  simpa only [hi] using hcol

theorem boundary_isCycle {v : Vec} (h : IsBoundary v) : IsCycle v := by
  obtain ⟨xs, rfl⟩ := h
  intro t
  induction xs with
  | nil =>
    have hz : outgoingList (differential []) basis₂ = [] := by
      generalize basis₂ = l
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp [outgoingList, differential] at *
        exact ih
    rw [hz]
    rfl
  | cons a l ih =>
    rw [differential, outgoing_add, column_isCycle a t, ih, Bool.false_xor]

theorem detected_cycle : IsCycle target ∧ classOf target ≠ 0 :=
  ⟨target_isCycle, class_nonzero⟩

end Barratt.Target
