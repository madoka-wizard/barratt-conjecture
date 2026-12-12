import Barratt.Geometry.Permute
import Barratt.Geometry.Turn
import Barratt.Topology.Smash

/-!
# Symmetries of a cubical smash square

Interchanging the two blocks acts by their permutation sign. Reversing
both copies of a single coordinate gives two inversions of the homotopy
class. This also covers squares of any two representatives whose classes
agree up to inversion.
-/

noncomputable section
namespace Barratt.Double
open CubeMap
open scoped unitInterval

abbrev Square (D : Based) := D.smash D

variable {N : Type} {D : Based}

def square (g : Rep N D) : Rep (N ⊕ N) (Square D) :=
  ⟨⟨fun y => D.pair D (g (y ∘ Sum.inl), g (y ∘ Sum.inr)), by
    apply (D.pair D).continuous.comp
    exact (g.val.continuous.comp
      (continuous_pi (f := fun y => y ∘ Sum.inl) (fun _ => continuous_apply _))).prodMk
      (g.val.continuous.comp
        (continuous_pi (f := fun y => y ∘ Sum.inr) (fun _ => continuous_apply _)))⟩, by
    intro y hy
    change D.pair D (g (y ∘ Sum.inl), g (y ∘ Sum.inr)) = _
    rcases Cube.boundary_sum_iff.mp hy with hl | hr
    · rw [GenLoop.boundary g _ hl]
      exact D.pair_left _ _
    · rw [GenLoop.boundary g _ hr]
      exact D.pair_right _ _⟩

theorem square_apply (g : Rep N D) (y : N ⊕ N → I) :
    square g y = D.pair D (g (y ∘ Sum.inl), g (y ∘ Sum.inr)) := rfl

theorem exchange (g : Rep N D) :
    post (D.exchange D) (square g) = Permute.pre (Equiv.sumComm N N) (square g) :=
  GenLoop.ext _ _ fun _ => rfl

theorem square_homotopic (f g : Rep N D) (h : GenLoop.Homotopic f g) :
    GenLoop.Homotopic (square f) (square g) := by
  obtain ⟨H⟩ := h
  refine ⟨{ toFun := fun p => D.pair D
              (H (p.1, p.2 ∘ Sum.inl), H (p.1, p.2 ∘ Sum.inr))
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · fun_prop
  · intro y
    rw [H.apply_zero, H.apply_zero]
    rfl
  · intro y
    rw [H.apply_one, H.apply_one]
    rfl
  · intro t y hy
    change D.pair D (H (t, y ∘ Sum.inl), H (t, y ∘ Sum.inr)) = square f y
    rw [GenLoop.boundary (square f) y hy]
    rcases Cube.boundary_sum_iff.mp hy with hl | hr
    · rw [H.eq_fst t hl, f.property _ hl]
      exact D.pair_left _ _
    · rw [H.eq_fst t hr, f.property _ hr]
      exact D.pair_right _ _

theorem congr (f g : Rep N D) (h : cl f = cl g) : cl (square f) = cl (square g) :=
  Quotient.sound (square_homotopic f g (Quotient.exact h))

variable [DecidableEq N]

theorem both_reflections (i : N) (g : Rep N D) :
    square (GenLoop.symmAt i g) =
      GenLoop.symmAt (Sum.inl i) (GenLoop.symmAt (Sum.inr i) (square g)) := by
  apply GenLoop.ext
  intro y
  simp only [GenLoop.symmAt, GenLoop.coe_copy, square_apply]
  apply congrArg (D.pair D)
  apply Prod.ext
  · apply congrArg g
    funext j
    simp
  · apply congrArg g
    funext j
    simp

variable [Nonempty N]

theorem inner (g f : Rep N D) (h : cl f = cl g ∨ cl f = (cl g)⁻¹) :
    cl (square f) = cl (square g) := by
  rcases h with h | h
  · exact congr _ _ h
  let i := Classical.arbitrary N
  have hr : cl f = cl (GenLoop.symmAt i g) :=
    h.trans (HomotopyGroup.inv_spec (i := i) (p := g))
  rw [congr f _ hr, both_reflections]
  unfold cl
  rw [← HomotopyGroup.inv_spec, ← HomotopyGroup.inv_spec, inv_inv]

theorem outer [Fintype N] (g : Rep N D) (h : Even (Fintype.card N)) :
    cl (post (D.exchange D) (square g)) = cl (square g) := by
  rw [exchange]
  apply Permute.even (fun i j hij f => Turn.swap_class i j hij f)
  rw [Permute.sign_sumComm]
  exact h.neg_one_pow

end Barratt.Double
