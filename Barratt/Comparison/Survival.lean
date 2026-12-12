import Std

/-!
# A lift to the third cofiber and the first two Adams obstructions

This is the exact-couple argument at the start of §4. In stem 104,
`V` models homotopy with coefficients in the cofiber of I³ → S and `H`
models homology. The groups `D₁`, `D₂`, `D₃` are in stem 103 of the first
three stages. The terms `A₁`, `A₂` are in the same stem of the first page.

The only use of the cofiber comparison is commutativity of the square
whose horizontal arrows are the connecting maps `boundary₃` and `boundary₁`.
The proof uses the defining representative rule for the derived differential,
without assuming the vanishing of either obstruction on the image of `V`.
-/

namespace Barratt.Survival

structure Couple (V H E : Type) [Zero E] (primitive : H → Prop) (d₂ : H → E) where
  D₁ : Type
  D₂ : Type
  D₃ : Type
  A₁ : Type
  A₂ : Type
  zero₁ : A₁
  zero₂ : A₂
  i₂ : D₂ → D₁
  i₃ : D₃ → D₂
  j₁ : D₁ → A₁
  j₂ : D₂ → A₂
  exact₁ : ∀ x, j₁ x = zero₁ ↔ ∃ y, i₂ y = x
  exact₂ : ∀ y, j₂ y = zero₂ ↔ ∃ z, i₃ z = y
  boundary₁ : H → D₁
  boundary₃ : V → D₃
  image : V → H
  natural : ∀ v, boundary₁ (image v) = i₂ (i₃ (boundary₃ v))
  /-- In filtration zero there are no incoming boundaries. -/
  first : ∀ h, primitive h ↔ j₁ (boundary₁ h) = zero₁
  /-- Representation on the first page, allowing a quotient of cycles. -/
  represents : A₂ → E → Prop
  represents_zero : ∀ e, represents zero₂ e → e = 0
  derived : ∀ h y, primitive h → i₂ y = boundary₁ h → represents (j₂ y) (d₂ h)

variable {V H E : Type} [Zero E] {primitive : H → Prop} {d₂ : H → E}

theorem primitive_iff (c : Couple V H E primitive d₂) (h : H) :
    primitive h ↔ ∃ y, c.i₂ y = c.boundary₁ h :=
  (c.first h).trans (c.exact₁ _)

/-- A third-stage lift of the boundary gives a second-stage lift whose
image on the first page is literally zero. -/
theorem of_third_stage (c : Couple V H E primitive d₂) (h : H) (z : c.D₃)
    (hz : c.i₂ (c.i₃ z) = c.boundary₁ h) : primitive h ∧ d₂ h = 0 := by
  have hp := (primitive_iff c h).mpr ⟨c.i₃ z, hz⟩
  have he := c.derived h (c.i₃ z) hp hz
  have hj : c.j₂ (c.i₃ z) = c.zero₂ := (c.exact₂ _).mpr ⟨z, rfl⟩
  rw [hj] at he
  exact ⟨hp, c.represents_zero _ he⟩

theorem survives (c : Couple V H E primitive d₂) (v : V) :
    primitive (c.image v) ∧ d₂ (c.image v) = 0 :=
  of_third_stage c (c.image v) (c.boundary₃ v) (c.natural v).symm

end Barratt.Survival
