import Std

/-!
# Degree 104 of the extended square

This is the finite algebra from §3 of the companion calculation. We work
with the product and Dyer–Lashof basis and the dual Steenrod action specified
there. The identification with the homology of a spectrum is external.
Degrees here are the actual degrees, with no shift by 48 or 96.
-/

namespace Barratt.Square

inductive Cell where
  | u | u' | l | l' | r | r' | t | t'
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq

open Cell

def cells : List Cell := [u, u', l, l', r, r', t, t']

@[simp] theorem cell_mem (x : Cell) : x ∈ cells := by cases x <;> decide

/-- From low bit to high bit, the upper cells of S/2, C and C. -/
def Cell.index : Cell → Nat
  | u => 0 | u' => 1 | l => 2 | l' => 3
  | r => 4 | r' => 5 | t => 6 | t' => 7

def Cell.degree : Cell → Nat
  | u => 48 | u' => 49 | l | r => 52
  | l' | r' => 53 | t => 56 | t' => 57

/-- The Cartan formula on U. Each upper Moore cell can be lowered by
Sq¹ and each upper C cell by Sq⁴, independently. Retain the identity. -/
def lower : Cell → List Cell
  | u => [u]
  | u' => [u, u']
  | l => [u, l]
  | l' => [u, u', l, l']
  | r => [u, r]
  | r' => [u, u', r, r']
  | t => [u, l, r, t]
  | t' => cells

theorem lower_cartan (x : Cell) :
    lower x = cells.filter (fun y => (x.index &&& y.index) == y.index) := by
  cases x <;> decide

inductive Term where
  | prod (x y : Cell)
  | q (x : Cell) (j : Nat)
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq

def Term.degree : Term → Nat
  | .prod x y => x.degree + y.degree
  | .q x j => x.degree + j

def Term.Admissible : Term → Prop
  | .prod x y => x.index < y.index
  | .q x j => x.degree ≤ j

/-- Products of distinct cells are unordered. Squares are the bottom Q-terms. -/
def product (x y : Cell) : Term :=
  if x = y then .q x x.degree
  else if x.index < y.index then .prod x y else .prod y x

def basisThrough (n : Nat) : List Term :=
  cells.flatMap fun x =>
    ((cells.filter (fun y => decide (x.index < y.index ∧ x.degree + y.degree ≤ n))).map
      (Term.prod x)) ++
    ((List.range' x.degree (n+1-2*x.degree)).map (Term.q x))

theorem mem_basisThrough (b : Term) (n : Nat) :
    b ∈ basisThrough n ↔ b.Admissible ∧ b.degree ≤ n := by
  cases b <;> simp [basisThrough, Term.Admissible, Term.degree, List.mem_range']
  rename_i x j
  constructor
  · rintro ⟨i, hi, hj⟩
    omega
  · intro h
    exact ⟨j - x.degree, by omega, by omega⟩

/-- Multiplicative recurrence for binomial coefficients. -/
def binom (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => binom n k * (n-k) / (k+1)

def oddBinom (n k : Nat) : Bool := binom n k % 2 == 1

/-- Cartan on products, Nishida on Q-classes. The result is a multiset
presented by a list. A coefficient is its multiplicity modulo two. -/
def dualSquare (d : Nat) : Term → List Term
  | .prod x y =>
    (lower x).flatMap fun a =>
      (lower y).filterMap fun b =>
        if x.degree - a.degree + (y.degree - b.degree) = d
        then some (product a b) else none
  | .q x j =>
    (lower x).filterMap fun a =>
      let e := x.degree - a.degree
      if d ≤ j ∧ 2*e ≤ d ∧ a.degree ≤ j-d+e ∧ oddBinom (j-d) (d-2*e)
      then some (.q a (j-d+e)) else none

/-- Restriction to one homogeneous degree. -/
def basis104 := (basisThrough 104).filter fun b => b.degree == 104

theorem mem_basis104 (b : Term) :
    b ∈ basis104 ↔ b.Admissible ∧ b.degree = 104 := by
  simp [basis104, mem_basisThrough]
  omega

theorem basis104_eq : basis104 =
    [.prod u t, .q u 56, .q u' 55, .prod l r, .q l 52, .q r 52] := by
  decide

/-- Coordinates in the order used in the paper. Booleans denote scalars
over the two-element field. -/
structure Vector where
  ut : Bool
  lr : Bool
  ll : Bool
  rr : Bool
  q56 : Bool
  q55' : Bool
  deriving Repr, DecidableEq

instance : Add Vector where
  add x y := ⟨x.ut ^^ y.ut, x.lr ^^ y.lr, x.ll ^^ y.ll, x.rr ^^ y.rr,
              x.q56 ^^ y.q56, x.q55' ^^ y.q55'⟩

instance : Zero Vector := ⟨⟨false, false, false, false, false, false⟩⟩

def xi : Vector := ⟨true, true, false, false, false, false⟩
def zeta : Vector := ⟨false, false, true, true, false, false⟩

def coordinates (f : Term → Bool) : Vector :=
  ⟨f (.prod u t), f (.prod l r), f (.q l 52), f (.q r 52), f (.q u 56), f (.q u' 55)⟩

def dot (x y : Vector) : Bool :=
  (x.ut && y.ut) ^^ (x.lr && y.lr) ^^ (x.ll && y.ll) ^^ (x.rr && y.rr) ^^
  (x.q56 && y.q56) ^^ (x.q55' && y.q55')

def coeff (x : Vector) (b : Term) : Bool :=
  dot x (coordinates (fun z => decide (z = b)))

theorem coordinates_coeff (x : Vector) : coordinates (coeff x) = x := by
  simp [coordinates, coeff, dot]

theorem coeff_coordinates (f : Term → Bool) (b : Term) (ha : b.Admissible)
    (hd : b.degree = 104) : coeff (coordinates f) b = f b := by
  have h := (mem_basis104 b).mpr ⟨ha, hd⟩
  rw [basis104_eq] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [coeff, coordinates, dot]

/-- The row of the dual square indexed by the output term z. -/
def row (d : Nat) (z : Term) : Vector :=
  coordinates fun b => (dualSquare d b).count z % 2 == 1

/-- Use every positive square and every output coordinate. -/
def Primitive (x : Vector) : Prop :=
  ∀ (d : Nat), 0 < d → ∀ z : Term, dot x (row d z) = false

theorem row_one : row 1 (.q u 55) = ⟨false,false,false,false,true,false⟩ := by decide
theorem row_two : row 2 (.q u 54) = ⟨false,false,false,false,true,true⟩ := by decide
theorem row_four : row 4 (.prod u l) = ⟨true,true,false,false,false,false⟩ := by decide
theorem row_eight : row 8 (.q u 48) = ⟨true,true,true,true,false,true⟩ := by decide

private theorem product_columns (d : Nat) (hd : 0 < d) :
    dualSquare d (.prod u t) =
      (if d = 4 then [.prod u l, .prod u r] else if d = 8 then [.q u 48] else []) ∧
    dualSquare d (.prod l r) =
      (if d = 4 then [.prod u r, .prod u l] else if d = 8 then [.q u 48] else []) ∧
    dualSquare d (.q l 52) = (if d = 8 then [.q u 48] else []) ∧
    dualSquare d (.q r 52) = (if d = 8 then [.q u 48] else []) := by
  by_cases h : d ≤ 8
  · have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have h48 : ¬48 ≤ 52-d+4 := by omega
    have h52 : ¬52 ≤ 52-d := by omega
    simp [dualSquare, lower, Cell.degree, h48, h52, show d ≠ 4 by omega, show d ≠ 8 by omega,
          show 4 ≠ d by omega, show 8 ≠ d by omega, show 0 ≠ d by omega]

private theorem row_pairs (d : Nat) (hd : 0 < d) (z : Term) :
    (row d z).ut = (row d z).lr ∧ (row d z).ll = (row d z).rr := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := product_columns d hd
  simp only [row, coordinates, h₁, h₂, h₃, h₄]
  by_cases he : d = 4 <;> simp [he, List.count_cons, Nat.add_comm]

/-- Full common kernel, with no truncation assumption about large operations. -/
theorem primitive_iff (x : Vector) :
    Primitive x ↔ x.ut = x.lr ∧ x.ll = x.rr ∧ x.q56 = false ∧ x.q55' = false := by
  constructor
  · intro hp
    have h₁ := hp 1 (by decide) (.q u 55)
    have h₂ := hp 2 (by decide) (.q u 54)
    have h₄ := hp 4 (by decide) (.prod u l)
    have h₈ := hp 8 (by decide) (.q u 48)
    rw [row_one] at h₁
    rw [row_two] at h₂
    rw [row_four] at h₄
    rw [row_eight] at h₈
    simp [dot] at h₁ h₂ h₄ h₈
    grind
  · rintro ⟨h₁,h₂,h₃,h₄⟩ d hd z
    obtain ⟨ha,hb⟩ := row_pairs d hd z
    simp [dot, h₁, h₂, h₃, h₄, ha, hb]

theorem primitive_span (x : Vector) :
    Primitive x ↔ x = 0 ∨ x = xi ∨ x = zeta ∨ x = xi + zeta := by
  rw [primitive_iff]
  rcases x with ⟨a,b,c,d,e,f⟩
  revert a b c d e f
  decide

/-- Only the t ⊗ u coordinate is considered. Transfer sums both orders
on products. The Q-terms of degree 104 are either squares, whose two
orders cancel, or come from the bottom Moore space. -/
def transferTU : Term → Bool
  | .prod x y => ((x == t) && (y == u)) ^^ ((x == u) && (y == t))
  | .q _ _ => false

def transfer (x : Vector) : Nat := (dot x (coordinates transferTU)).toNat

theorem transfer_eq (x : Vector) : transfer x = x.ut.toNat := by
  simp +ground [transfer, coordinates, transferTU, dot]

theorem classify (x : Vector) (hp : Primitive x) (ht : transfer x = 1) :
    x = xi ∨ x = xi + zeta := by
  rcases (primitive_span x).mp hp with rfl | rfl | rfl | rfl
  · contradiction
  · exact Or.inl rfl
  · contradiction
  · exact Or.inr rfl

end Barratt.Square
