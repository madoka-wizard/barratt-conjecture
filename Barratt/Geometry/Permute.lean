import Barratt.Topology.Moore
import Mathlib.GroupTheory.Perm.Sign

/-!
# Orientation of cubical permutations

The only geometric ingredient here is the effect of one transposition.
The sign rule then follows by induction. Swapping two blocks of equal
size swaps one pair of coordinates for each position in a block.
-/

noncomputable section
namespace Barratt.Permute
open CubeMap Equiv
open scoped unitInterval

variable {N : Type} {D : Based}

def pre (e : Perm N) (g : Rep N D) : Rep N D :=
  ⟨⟨fun y => g (y ∘ e), g.val.continuous.comp
    (continuous_pi (f := fun y => y ∘ e) (fun _ => continuous_apply _))⟩, by
    rintro y ⟨k,hk⟩
    apply g.property
    exact ⟨e.symm k, by simpa only [Function.comp_apply, Equiv.apply_symm_apply]⟩⟩

theorem pre_apply (e : Perm N) (g : Rep N D) (y : N → I) :
    pre e g y = g (y ∘ e) := rfl

theorem pre_mul (e f : Perm N) (g : Rep N D) : pre (e*f) g = pre e (pre f g) :=
  GenLoop.ext _ _ fun _ => rfl

theorem pre_one (g : Rep N D) : pre 1 g = g :=
  GenLoop.ext _ _ fun _ => rfl

variable [DecidableEq N] [Fintype N]

theorem sign_rule [Nonempty N]
    (sw : ∀ i j : N, i ≠ j → ∀ g : Rep N D, cl (pre (swap i j) g) = (cl g)⁻¹)
    (e : Perm N) (g : Rep N D) :
    cl (pre e g) = if Perm.sign e = 1 then cl g else (cl g)⁻¹ := by
  induction e using Perm.swap_induction_on with
  | one => simp [pre_one]
  | swap_mul f i j hij ih =>
    rw [pre_mul, sw _ _ hij, ih, Perm.sign_mul, Perm.sign_swap hij]
    have hn : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or (Perm.sign f) with h | h <;> simp [h, hn]

theorem even [Nonempty N]
    (sw : ∀ i j : N, i ≠ j → ∀ g : Rep N D, cl (pre (swap i j) g) = (cl g)⁻¹)
    (e : Perm N) (he : Perm.sign e = 1) (g : Rep N D) : cl (pre e g) = cl g := by
  rw [sign_rule sw e g, if_pos he]

private def twoBlocks (α : Type) : (α ⊕ α) ≃ α × Bool where
  toFun := Sum.elim (fun x => (x,false)) (fun x => (x,true))
  invFun p := if p.2 then Sum.inr p.1 else Sum.inl p.1
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨x, b⟩; cases b <;> rfl

theorem sign_sumComm :
    Perm.sign (sumComm N N) = (-1) ^ Fintype.card N := by
  let flips : N → Perm Bool := fun _ => swap false true
  have h := Perm.sign_eq_sign_of_equiv (sumComm N N) (prodCongrRight flips)
    (twoBlocks N) (by intro x; cases x <;> rfl)
  rw [h, Perm.sign_prodCongrRight]
  simp only [flips, Perm.sign_swap (show false ≠ true by decide),
    Finset.prod_const, Finset.card_univ]
  rfl

theorem sign_both (e : Perm N) : Perm.sign (sumCongr e e) = 1 := by
  rw [Perm.sign_sumCongr]
  rcases Int.units_eq_one_or (Perm.sign e) with h | h <;> simp [h]

end Barratt.Permute
