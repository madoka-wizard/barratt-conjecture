import Barratt.Topology.Unslice

/-!
# The inverse cubical adjunction

Evaluation in the zeroth direction is inverse to taking slices.
The evaluation also acts on homotopies relative to the cube boundary,
so both maps descend to the homotopy groups.
-/

noncomputable section
namespace Barratt

open CubeMap Sphere
open scoped unitInterval Topology

variable {D : Based}

def unadjoint (g : Rep I101 (loops D)) : Rep (Fin 102) D := by
  refine ⟨⟨fun y => g (fun i => y i.val) (y 0), by fun_prop⟩, ?_⟩
  rintro y ⟨i,hi⟩
  change g (fun j => y j.val) (y 0) = D.pt
  by_cases he : i = 0
  · subst i
    rcases hi with h | h <;> rw [h] <;> simp
  · have hb := GenLoop.boundary g (fun j => y j.val) ⟨⟨i,he⟩,hi⟩
    rw [hb]
    rfl

theorem unadjoint_apply (g : Rep I101 (loops D)) (y : Fin 102 → I) :
    unadjoint g y = g (fun j => y j.val) (y 0) := rfl

theorem unadjoint_adjoint (g : Rep (Fin 102) D) : unadjoint (adjoint g) = g := by
  apply GenLoop.ext
  intro y
  rw [unadjoint_apply, adjoint_apply]
  exact congrArg g ((Cube.splitAt 0).left_inv y)

theorem adjoint_unadjoint (g : Rep I101 (loops D)) : adjoint (unadjoint g) = g := by
  apply GenLoop.ext
  intro y
  apply Path.ext
  funext t
  change adjoint (unadjoint g) y t = g y t
  rw [adjoint_apply, unadjoint_apply]
  have h := (Cube.splitAt (0 : Fin 102)).right_inv (t,y)
  exact congrArg (fun z : I × (I101 → I) => g z.2 z.1) h

theorem unadjoint_homotopic {g f : Rep I101 (loops D)} (h : GenLoop.Homotopic g f) :
    GenLoop.Homotopic (unadjoint g) (unadjoint f) := by
  obtain ⟨H⟩ := h
  refine ⟨{ toFun := fun ty => H (ty.1, fun i => ty.2 i.val) (ty.2 0)
            continuous_toFun := by fun_prop
            map_zero_left := fun y => by rw [H.apply_zero]; rfl
            map_one_left := fun y => by rw [H.apply_one]; rfl
            prop' := ?_ }⟩
  rintro t y ⟨i,hi⟩
  change H (t, fun j => y j.val) (y 0) = unadjoint g y
  rw [unadjoint_apply]
  by_cases he : i = 0
  · subst i
    rcases hi with h | h <;> rw [h] <;> simp
  · rw [H.eq_fst t (show (fun j : I101 => y j.val) ∈ Cube.boundary I101 from ⟨⟨i,he⟩,hi⟩)]
    rfl

def adjointEquiv (D : Based) : HomotopyGroup (Fin 102) D.carrier D.pt ≃*
    HomotopyGroup I101 (loops D).carrier (loops D).pt where
  toFun := adjointHom D
  invFun := Quotient.map (unadjoint (D := D)) (fun _ _ h => unadjoint_homotopic h)
  left_inv x := Quotient.inductionOn x fun p => congrArg cl (unadjoint_adjoint (D := D) p)
  right_inv x := Quotient.inductionOn x fun p => congrArg cl (adjoint_unadjoint (D := D) p)
  map_mul' := map_mul (adjointHom D)

theorem adjoint_injective (D : Based) : Function.Injective (adjointHom D) :=
  (adjointEquiv D).injective

end Barratt
