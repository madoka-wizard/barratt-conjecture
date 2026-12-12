import Std

/-!
# The gap in the sphere chart and passage to the skeleton

This file proves the arithmetic exclusion in §2 of the companion, for
arbitrarily large generator indices. The topological inputs are isolated
in `Lin` (generation and the adjacent product relation) and `Tower`
(cellular exact sequences and convergence for the lifted map).
No rank table is used.
-/

namespace Barratt.Gap

def h (i : Nat) := 2 ^ i - 1
def c (i : Nat) := 11 * 2 ^ i - 3
def stem (xs : List Nat) := (xs.map h).sum

theorem exclude_c (i : Nat) : c i < 46 ∨ 55 < c i := by
  unfold c
  by_cases hi : i ≤ 2
  · have := Nat.pow_le_pow_right (n := 2) (by decide) hi
    omega
  · have := Nat.pow_le_pow_right (n := 2) (by decide) (show 3 ≤ i by omega)
    omega

private theorem h_cases (i : Nat) :
    h i ≤ 7 ∨ (i = 4 ∧ h i = 15) ∨ (i = 5 ∧ h i = 31) ∨ 63 ≤ h i := by
  by_cases hi : i ≤ 3
  · left
    unfold h
    have := Nat.pow_le_pow_right (n := 2) (by decide) hi
    omega
  by_cases hi' : 6 ≤ i
  · right; right; right
    unfold h
    have := Nat.pow_le_pow_right (n := 2) (by decide) hi'
    omega
  rcases (show i = 4 ∨ i = 5 by omega) with rfl | rfl <;> decide

private theorem triple (i j k : Nat) (lo : 46 ≤ h i + (h j + h k))
    (hi : h i + (h j + h k) ≤ 55) :
    (4 = i ∨ 4 = j ∨ 4 = k) ∧ (5 = i ∨ 5 = j ∨ 5 = k) := by
  have a := h_cases i
  have b := h_cases j
  have d := h_cases k
  omega

/-- Every candidate in these stems and filtrations has adjacent factors
`h₄` and `h₅`. Padding by `h₀` does not change the stem. -/
theorem forced_factors (xs : List Nat) (len : xs.length ≤ 3)
    (lo : 46 ≤ stem xs) (hi : stem xs ≤ 55) : 4 ∈ xs ∧ 5 ∈ xs := by
  have hz : h 0 = 0 := rfl
  match xs with
  | [] => simp [stem] at lo
  | [i] =>
    simp [stem] at lo hi
    simpa using triple i 0 0 (by simpa [hz]) (by simpa [hz])
  | [i,j] =>
    simp [stem] at lo hi
    simpa using triple i j 0 (by simpa [hz]) (by simpa [hz])
  | [i,j,k] =>
    simp [stem] at lo hi
    simpa using triple i j k lo hi
  | _ :: _ :: _ :: _ :: _ => simp at len

/-- Objects needed to speak about the low-filtration sphere groups,
indexed by stem and filtration. -/
structure Sphere where
  E : Nat → Nat → Type
  zero : ∀ k s, E k s
  add : ∀ k s, E k s → E k s → E k s
  add_zero : ∀ k s, add k s (zero k s) (zero k s) = zero k s
  product : ∀ xs, E (stem xs) xs.length
  exotic : ∀ i, E (c i) 3

/-- Finite sums over the field of two elements. -/
inductive Span (S : Sphere) : ∀ k s, S.E k s → Prop where
  | zero (k s) : Span S k s (S.zero k s)
  | product (xs) : Span S (stem xs) xs.length (S.product xs)
  | exotic (i) : Span S (c i) 3 (S.exotic i)
  | sum (k s) (x y : S.E k s) :
    Span S k s x → Span S k s y → Span S k s (S.add k s x y)

/-- Imported mathematical hypotheses, stated for all stems. -/
structure Lin extends Sphere where
  generated : ∀ k s, s ≤ 3 → ∀ x, Span toSphere k s x
  adjacent : ∀ xs i, i ∈ xs → i + 1 ∈ xs → product xs = zero (stem xs) xs.length

theorem sphere_vanish (S : Lin) (k s : Nat) (lo : 46 ≤ k) (hi : k ≤ 55)
    (hs : s ≤ 3) (x : S.E k s) : x = S.zero k s := by
  have hx := S.generated k s hs x
  induction hx with
  | zero => rfl
  | product xs =>
    obtain ⟨h4,h5⟩ := forced_factors xs hs lo hi
    exact S.adjacent xs 4 h4 h5
  | exotic i =>
    have := exclude_c i
    omega
  | sum k s x y _ _ ihx ihy =>
    rw [ihx lo hi hs, ihy lo hi hs, S.add_zero]

universe u

/-- Structural data in stem 102. For the step from the `j`-skeleton
to the next one, the wedge of spheres in the quotient has one summand
for each element of `cells (j + 1)`. The source of `includeLift` models
the homotopy group of the 56-skeleton. `G` is its filtration and `F` the
filtration on the ambient group. -/
structure Tower (A : Type u) extends Lin where
  cells : Nat → Type
  sk : Nat → Nat → Type
  skZero : ∀ j s, sk j s
  empty : ∀ s (x : sk 46 s), x = skZero 46 s
  /-- Ext is contravariant in cohomology, hence covariant in the space. -/
  includeSk : ∀ j s, sk j s → sk (j+1) s
  collapse : ∀ j s, sk (j+1) s → (cells (j+1) → E (102 - (j+1)) s)
  include_zero : ∀ j s, includeSk j s (skZero j s) = skZero (j+1) s
  exactness : ∀ j s, 46 ≤ j → j ≤ 55 → ∀ x,
    collapse j s x = (fun _ => zero (102 - (j+1)) s) → ∃ z, includeSk j s z = x
  /-- Every element at infinity is represented on the second page. -/
  infinity : Nat → Type
  infZero : ∀ s, infinity s
  represents : ∀ s, sk 56 s → infinity s → Prop
  represented : ∀ s z, ∃ x, represents s x z
  represents_zero : ∀ s z, represents s (skZero 56 s) z → z = infZero s
  /-- Convergence identifies the successive filtration quotients. -/
  source : Type u
  includeLift : source → A
  G : Nat → source → Prop
  F : Nat → A → Prop
  start : ∀ y, G 0 y
  graded : ∀ s y, G s y → infinity s
  next : ∀ s y (h : G s y), graded s y h = infZero s → G (s+1) y
  natural : ∀ s y, G s y → F s (includeLift y)

variable {A : Type u}

/-- A factorization through the 56-skeleton. -/
def Tower.lifts (T : Tower A) (x : A) : Prop := ∃ y, T.includeLift y = x

theorem skeleton_vanish (T : Tower A) (n s : Nat) (hn : n ≤ 10) (hs : s ≤ 3)
    (x : T.sk (46+n) s) : x = T.skZero (46+n) s := by
  induction n with
  | zero => exact T.empty s x
  | succ n ih =>
    have zero_row : T.collapse (46+n) s x = fun _ => T.zero (102 - (46+n+1)) s := by
      funext i
      exact sphere_vanish T.toLin _ s (by omega) (by omega) hs (T.collapse (46+n) s x i)
    obtain ⟨z,hz⟩ := T.exactness (46+n) s (by omega) (by omega) x zero_row
    rw [← hz, ih (by omega) z, T.include_zero]
    rfl

theorem infinity_vanish (T : Tower A) (s : Nat) (hs : s ≤ 3) (z : T.infinity s) :
    z = T.infZero s := by
  obtain ⟨x,hx⟩ := T.represented s z
  rw [skeleton_vanish T 10 s (by decide) hs x] at hx
  exact T.represents_zero s z hx

theorem filtration_on_source (T : Tower A) (y : T.source) (s : Nat) (hs : s ≤ 4) :
    T.G s y := by
  induction s with
  | zero => exact T.start y
  | succ s ih =>
    apply T.next s y (ih (by omega))
    exact infinity_vanish T s (by omega) _

/-- The conclusion of Lemma 2 from the lift, low-filtration generators,
cellular exactness, convergence, and functoriality. -/
theorem filtration (T : Tower A) (x : A) (hx : T.lifts x) : T.F 4 x := by
  obtain ⟨y,rfl⟩ := hx
  exact T.natural 4 y (filtration_on_source T y 4 (by decide))

end Barratt.Gap
