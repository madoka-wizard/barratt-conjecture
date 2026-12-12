import Barratt.James.Coefficient

/-!
# The Atiyah–Hirzebruch edge calculation in §1 of the companion

In the notation of the paper, the three successive bottom maps on π₃
go from the 2-local sphere to D, then D², then B = (S/8) ∧ D². The first
is controlled by the exact sequence of the Moore cofiber. The other
two have retractions. `Moore` states these geometric inputs.

The source of the fourth differential is a triple of residues mod four.
`Input` specifies the attaching maps on its three generators and the
coordinates of the edge of the pinched class. The formula for d₄, the
order of its image, and the congruence for the top word coefficients
are conclusions.
-/

namespace Barratt.Edge

open James

structure Moore where
  S : Type
  D : Type
  DD : Type
  B : Type
  /-- Integer multiples of the stable Hopf element in the 2-local sphere. -/
  nu : Int → S
  generates : ∀ x, ∃ k, nu k = x
  cyclic : ∀ i j, nu i = nu j ↔ i % 8 = j % 8
  four : S → S
  multiple : ∀ i, four (nu i) = nu (4*i)
  bottom : S → D
  exactness : ∀ x, bottom x = bottom (nu 0) ↔ ∃ y, four y = x
  second : D → DD
  outer : DD → B
  retract₁ : DD → D
  retract₂ : B → DD
  split₁ : ∀ x, retract₁ (second x) = x
  split₂ : ∀ x, retract₂ (outer x) = x

def Moore.nuB (m : Moore) (i : Int) : m.B := m.outer (m.second (m.bottom (m.nu i)))

/-- The first cofiber reduces the order to four. -/
theorem bottom_order (m : Moore) (i : Int) :
    m.bottom (m.nu i) = m.bottom (m.nu 0) ↔ i % 4 = 0 := by
  rw [m.exactness]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨k, rfl⟩ := m.generates y
    rw [m.multiple, m.cyclic] at hy
    omega
  · intro hi
    refine ⟨m.nu (i / 4), ?_⟩
    rw [m.multiple, show 4 * (i / 4) = i by omega]

/-- The two split maps preserve this order. -/
theorem nuB_order (m : Moore) (i : Int) : m.nuB i = m.nuB 0 ↔ i % 4 = 0 := by
  rw [← bottom_order m i]
  unfold Moore.nuB
  constructor
  · intro h
    have h₁ := congrArg m.retract₂ h
    rw [m.split₂, m.split₂] at h₁
    have h₂ := congrArg m.retract₁ h₁
    rwa [m.split₁, m.split₁] at h₂
  · exact fun h => congrArg m.outer (congrArg m.second h)

/-- Slots of the three remaining copies of the Hopf cone after pinching. -/
inductive Slot where
  | second | third | fourth

open Slot Letter

def coordinateTest (s : Slot) (w : Word) : Int :=
  let x := match s with
    | second => w.2.1
    | third => w.2.2.1
    | fourth => w.2.2.2
  if hopf x then edge w else 0

set_option maxHeartbeats 800000 in
theorem row_second : row (coordinateTest second) = [((c,c,b,b),1)] := by decide

set_option maxHeartbeats 800000 in
theorem row_third : row (coordinateTest third) = [((c,a,d,b),1)] := by decide

set_option maxHeartbeats 800000 in
theorem row_fourth : row (coordinateTest fourth) = [((c,a,b,d),1)] := by decide

theorem sum_coordinates (top : Word → Int) :
    evaluate top edge = evaluate top (coordinateTest second) +
      evaluate top (coordinateTest third) + evaluate top (coordinateTest fourth) := by
  simp [evaluate, edge_row, row_second, row_third, row_fourth]
  omega

abbrev Triple := Fin 4 × Fin 4 × Fin 4

def axis : Slot → Triple
  | second => (1,0,0)
  | third => (0,1,0)
  | fourth => (0,0,1)

def coord (p : Triple) : Slot → Fin 4
  | second => p.1
  | third => p.2.1
  | fourth => p.2.2

def add (x y : Triple) : Triple := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)

def scale (x : Triple) : Nat → Triple
  | 0 => (0,0,0)
  | n+1 => add (scale x n) x

theorem decompose :
    ∀ x y z : Fin 4, (x,y,z) = add (add (scale (axis second) x.val)
      (scale (axis third) y.val)) (scale (axis fourth) z.val) := by decide

/-- Inputs from the AHSS. The pinched class is in the abutment, and the
map to E⁴ sends any such class to a cycle. The equal signs on the three
coordinates use the even dimensions of the Hopf cone cells. -/
structure Input (top : Word → Int) where
  m : Moore
  plus : m.B → m.B → m.B
  nuB_add : ∀ i j, plus (m.nuB i) (m.nuB j) = m.nuB (i+j)
  d₄ : Triple → m.B
  d₄_zero : d₄ (0,0,0) = m.nuB 0
  additive : ∀ x y, d₄ (add x y) = plus (d₄ x) (d₄ y)
  attaching : ∀ i, d₄ (axis i) = m.nuB 1
  abutment : Type
  edgeOf : abutment → Triple
  permanent : ∀ x, d₄ (edgeOf x) = m.nuB 0
  pinched : abutment
  coordinates : ∀ i, ((coord (edgeOf pinched) i).val : Int) =
    evaluate top (coordinateTest i) % 4

variable {top : Word → Int}

theorem d₄_scale (e : Input top) (s : Slot) (n : Nat) :
    e.d₄ (scale (axis s) n) = e.m.nuB n := by
  induction n with
  | zero => exact e.d₄_zero
  | succ n ih =>
    rw [scale, e.additive, ih, e.attaching, e.nuB_add, Int.natCast_succ]

theorem d₄_formula (e : Input top) (p : Triple) :
    e.d₄ p = e.m.nuB ((p.1.val : Int) + p.2.1.val + p.2.2.val) := by
  obtain ⟨x,y,z⟩ := p
  change e.d₄ (x,y,z) = e.m.nuB ((x.val : Int) + y.val + z.val)
  rw [decompose x y z, e.additive, e.additive, d₄_scale, d₄_scale, d₄_scale,
    e.nuB_add, e.nuB_add]

theorem edge_cycle (e : Input top) : evaluate top edge % 4 = 0 := by
  have h := e.permanent e.pinched
  rw [d₄_formula, nuB_order] at h
  have h₂ := e.coordinates second
  have h₃ := e.coordinates third
  have h₄ := e.coordinates fourth
  simp only [coord] at h₂ h₃ h₄
  rw [sum_coordinates]
  omega

end Barratt.Edge
