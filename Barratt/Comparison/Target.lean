import Barratt.Comparison.Square

/-!
# Detecting the target of the Adams differential

This is the lambda-algebra calculation of §5 of the companion note. Internal
degree is 105. The three coordinates used for detection are read **after**
applying the lambda relations. The differential uses the same Cartan/Nishida
action as the calculation in filtration zero.

Lists of monomials denote sums over the field of two elements. Repeated
entries are allowed. The map `vector` takes their parity coordinate by
coordinate. All certificates below are checked by the kernel.
-/

namespace Barratt.Target

open Barratt.Square (Cell dualSquare oddBinom basisThrough mem_basisThrough)

/-- Differential of a single generator λᵢ. Only j with j+1 ≤ i−j−1
can contribute. Indices in the result are already admissible. -/
def dLambda (i : Nat) : List (Nat × Nat) :=
  (List.range (i / 2)).filterMap fun j =>
    if oddBinom (i - j - 1) (j + 1) then some (i - j - 1, j) else none

/-- Reduction of a word of length two. In the inadmissible case only
j with 2j+1 ≤ m can contribute. In particular m = 0 gives the empty
sum, avoiding a truncated subtraction in the upper binomial index. -/
def reducePair (i k : Nat) : List (Nat × Nat) :=
  if k ≤ 2*i then [(i, k)] else
    let m := k - 2*i - 1
    (List.range ((m + 1) / 2)).filterMap fun j =>
      if oddBinom (m - j - 1) j then some (i + m - j, 2*i + 1 + j) else none

theorem reducePair_admissible {i k a b : Nat} (h : (a, b) ∈ reducePair i k) :
    b ≤ 2*a ∧ a+b = i+k := by
  unfold reducePair at h
  split at h
  · simp at h
    omega
  · obtain ⟨j, hj, hj'⟩ := List.mem_filterMap.mp h
    have := List.mem_range.mp hj
    split at hj' <;> simp at hj'
    omega

theorem dLambda_admissible {i a b : Nat} (h : (a, b) ∈ dLambda i) :
    b ≤ 2*a ∧ a+b+1 = i := by
  obtain ⟨j, hj, hj'⟩ := List.mem_filterMap.mp h
  have := List.mem_range.mp hj
  split at hj' <;> simp at hj'
  omega

theorem lambda_identities :
    dLambda 7 = [] ∧ dLambda 5 = [(3, 1)] ∧ dLambda 3 = [] ∧
    reducePair 0 6 = [(5, 1), (4, 2), (3, 3)] ∧
    reducePair 1 5 = [(3, 3)] ∧ reducePair 1 3 = [] := by decide

/-- Monomial z λᵢ λⱼ. We take coordinates in a space containing all
such words, with zero coefficients outside the relevant bidegree. -/
structure Term where
  z : Square.Term
  i : Nat
  j : Nat
  deriving DecidableEq, Repr

abbrev Vec := Term → Bool

def vector (l : List Term) : Vec :=
  fun t => l.foldr (fun s acc => decide (s = t) ^^ acc) false

def add (v w : Vec) : Vec := fun t => v t ^^ w t

/-- All positive dual squares on z, indexed by d−1. The bottom degree
of the extended square is 96. -/
def lower (z : Square.Term) : List (Square.Term × Nat) :=
  (List.range (z.degree - 96)).flatMap fun i =>
    (dualSquare (i + 1) z).map fun y => (y, i)

/-- Differential of z λᵢ to words of length two, with multiplicities. -/
def rawColumn (z : Square.Term) (i : Nat) : List Term :=
  ((dLambda i).map fun p => ⟨z, p.1, p.2⟩) ++
  ((lower z).flatMap fun q =>
    (reducePair q.2 i).map fun p => ⟨q.1, p.1, p.2⟩)

def column (z : Square.Term) (i : Nat) : Vec := vector (rawColumn z i)

/-- Every basis monomial in filtration one and internal degree 105.
There is no choice of λ-index once the homology basis element is fixed. -/
structure Incoming where
  z : Square.Term
  i : Nat
  valid : z.Admissible
  degree : z.degree + i = 104

/-- Linear extension to an arbitrary finite sum of incoming monomials. -/
def differential : List Incoming → Vec
  | [] => fun _ => false
  | x :: xs => add (column x.z x.i) (differential xs)

def IsBoundary (v : Vec) : Prop := ∃ xs : List Incoming, differential xs = v

def a : Square.Term := .q .u 49
def b : Square.Term := .q .u' 50

def monomial : Term := ⟨a, 3, 3⟩

/-- Representative of a h₂². -/
def target : Vec := vector [monomial]

/-- The Leibniz rule *before* reducing words of length three. -/
def rawOutgoing (t : Term) : List (Square.Term × Nat × Nat × Nat) :=
  ((lower t.z).map fun q => (q.1, q.2, t.i, t.j)) ++
  ((dLambda t.i).map fun p => (t.z, p.1, p.2, t.j)) ++
  ((dLambda t.j).map fun p => (t.z, t.i, p.1, p.2))

theorem target_bidegree :
    a.Admissible ∧ monomial.j ≤ 2*monomial.i ∧
    monomial.z.degree + monomial.i + monomial.j = 103 := by
  constructor
  · change 48 ≤ 49
    decide
  · decide

/-- The outgoing differential is zero even before imposing lambda relations. -/
theorem target_cycle : rawOutgoing monomial = [] := by decide

def coordinates (v : Vec) : Bool × Bool × Bool :=
  (v monomial, v ⟨a, 4, 2⟩, v ⟨b, 3, 1⟩)

def detect (v : Vec) : Bool :=
  v monomial ^^ v ⟨a, 4, 2⟩ ^^ v ⟨b, 3, 1⟩

theorem detect_add (v w : Vec) : detect (add v w) = (detect v ^^ detect w) := by
  simp only [detect, add, Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]

theorem detect_target : detect target = true := by decide

theorem incoming_count : (basisThrough 104).length = 29 := by decide +kernel

theorem four_columns :
    coordinates (column a 7) = (false, false, false) ∧
    coordinates (column (.q .u 50) 6) = (true, true, false) ∧
    coordinates (column b 5) = (true, false, true) ∧
    coordinates (column (.q .u' 52) 3) = (false, false, false) := by decide +kernel

/-- The certificate checks every incoming column, including products and
the other Q-classes, directly from the formulas. -/
theorem all_columns :
    (basisThrough 104).all (fun z => !detect (column z (104 - z.degree))) = true := by
  decide +kernel

theorem detect_column (x : Incoming) : detect (column x.z x.i) = false := by
  have h := x.degree
  have hx : x.z ∈ basisThrough 104 :=
    (mem_basisThrough x.z 104).mpr ⟨x.valid, by omega⟩
  have hcol := List.all_eq_true.mp all_columns x.z hx
  have hi : 104 - x.z.degree = x.i := by omega
  simpa only [hi, Bool.not_eq_true'] using hcol

theorem detect_boundary {v : Vec} (h : IsBoundary v) : detect v = false := by
  obtain ⟨xs, rfl⟩ := h
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [differential, detect_add, detect_column, ih, Bool.false_xor]

theorem nonboundary : ¬ IsBoundary target := by
  intro h
  have hzero := detect_boundary h
  rw [detect_target] at hzero
  contradiction

/-! We use the ambient quotient of cochains by boundaries. It contains
the quotient of cycles by boundaries, so equality and nonvanishing of
cycle classes can be tested here without choosing a basis for Ext. -/

private def zeroVec : Vec := fun _ => false

private theorem add_zeroVec (v : Vec) : add v zeroVec = v := by
  funext t
  exact Bool.xor_false _

private theorem differential_append (xs ys : List Incoming) :
    differential (xs ++ ys) = add (differential xs) (differential ys) := by
  induction xs with
  | nil => funext t; exact (Bool.false_xor _).symm
  | cons x xs ih =>
    rw [List.cons_append, differential, ih, differential]
    funext t
    exact (Bool.xor_assoc _ _ _).symm

theorem IsBoundary.add_closed {v w : Vec} (hv : IsBoundary v) (hw : IsBoundary w) :
    IsBoundary (add v w) := by
  obtain ⟨xs, rfl⟩ := hv
  obtain ⟨ys, rfl⟩ := hw
  exact ⟨xs ++ ys, differential_append xs ys⟩

private def congruence : Setoid Vec where
  r v w := IsBoundary (add v w)
  iseqv := {
    refl := fun v => by
      refine ⟨[], ?_⟩
      funext t
      exact (Bool.xor_self _).symm
    symm := fun {v w} h => by
      have hcomm : add w v = add v w := by funext t; exact Bool.xor_comm _ _
      rw [hcomm]
      exact h
    trans := fun {u v w} huv hvw => by
      have he : add (add u v) (add v w) = add u w := by
        funext t
        simp only [add, Bool.xor_assoc, ← Bool.xor_assoc (v t) (v t),
          Bool.xor_self, Bool.false_xor]
      rw [← he]
      exact huv.add_closed hvw
  }

def ModBoundaries := Quotient congruence

def classOf (v : Vec) : ModBoundaries := Quotient.mk congruence v

instance : Zero ModBoundaries := ⟨classOf zeroVec⟩

instance : Add ModBoundaries where
  add u v := Quotient.liftOn₂ (s₁ := congruence) (s₂ := congruence) u v
    (fun x y => classOf (add x y)) (by
      intro x y x' y' hx hy
      apply Quotient.sound
      change IsBoundary (add (add x y) (add x' y'))
      have he : add (add x y) (add x' y') = add (add x x') (add y y') := by
        funext t
        simp only [add, Bool.xor_left_comm, Bool.xor_comm]
      rw [he]
      exact IsBoundary.add_closed hx hy)

theorem add_zero (u : ModBoundaries) : u + 0 = u := by
  refine Quotient.inductionOn (s := congruence) (motive := fun q : ModBoundaries =>
    q + 0 = q) u ?_
  intro v
  exact congrArg classOf (add_zeroVec v)

theorem class_zero_iff (v : Vec) : classOf v = 0 ↔ IsBoundary v := by
  constructor
  · intro h
    have hb : IsBoundary (add v zeroVec) := Quotient.exact (s := congruence) h
    rwa [add_zeroVec] at hb
  · intro hb
    apply Quotient.sound
    change IsBoundary (add v zeroVec)
    rwa [add_zeroVec]

theorem class_nonzero : classOf target ≠ 0 :=
  fun h => nonboundary ((class_zero_iff _).mp h)

end Barratt.Target
