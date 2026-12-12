import Barratt.Topology.Moore
import Barratt.Topology.Pinch

/-!
The comparison sphere of §1, constructed by gluing two nullhomotopies.
The suspension adjunction is implemented by working directly in Ω¹⁰¹X.
A point of this mapping space is adjoint to a map S¹⁰⁰ → ΩX.
A path from the fourfold multiple to the constant map is the extra datum
required for extension over the corresponding Moore space.
-/

noncomputable section
namespace Barratt.Sphere
open CubeMap

abbrev I101 := { i : Fin 102 // i ≠ 0 }
def dir : I101 := ⟨1, by decide⟩
instance : Nonempty I101 := ⟨dir⟩

theorem dimension : Fintype.card I101 = 101 := by
  simp [I101, Fintype.card_subtype_compl]

abbrev BottomGroup := HomotopyGroup I101 SigmaA.carrier SigmaA.pt

/-- Only the values of the Samelson identities on φ are needed.
lBoth applies (12)(34) to L, mSwap applies (13)(24) to M. -/
structure Bracket where
  ell : Rep I101 SigmaA
  l34 : BottomGroup
  lBoth : BottomGroup
  m : BottomGroup
  mSwap : BottomGroup
  antiL : lBoth = l34⁻¹
  fixedL : lBoth = cl ell
  jacobi : m = cl ell * l34⁻¹
  antiM : mSwap = m⁻¹
  fixedM : mSwap = m

namespace Bracket

theorem twice (b : Bracket) : cl b.ell ^ 2 = b.m := by
  rw [b.jacobi, ← b.antiL, b.fixedL, pow_two]

theorem four (b : Bracket) : cl b.ell ^ 4 = 1 := by
  have hm : b.m = b.m⁻¹ := b.fixedM.symm.trans b.antiM
  calc
    cl b.ell ^ 4 = (cl b.ell ^ 2) ^ 2 := pow_mul _ 2 2
    _ = b.m * b.m := by rw [b.twice, pow_two]
    _ = 1 := by exact (congrArg (b.m * ·) hm).trans (mul_inv_cancel _)

def start (b : Bracket) := repeatDouble dir 2 b.ell
abbrev Filling (b : Bracket) := Path b.start GenLoop.const
abbrev Mixed (b : Bracket) := Path (post inclusion b.start) GenLoop.const

/-- This is λ on the cone coordinate. The proof constructs a filling
in ΣA, before the inclusion into X. -/
theorem fill (b : Bracket) : Nonempty b.Filling := by
  apply (null_iff _).mp
  rw [start, cl_repeat]
  exact b.four

def included (b : Bracket) (l : b.Filling) : b.Mixed :=
  (l.map (post inclusion).continuous).cast rfl (post_const _).symm

end Bracket

/-- The extension from the cone in the first variable is geometric input.
There is no choice of λ or witness in π₁₀₂ in this record. -/
structure Construction extends Bracket where
  mixed : toBracket.Mixed

namespace Construction

abbrev Loop := Path (GenLoop.const : Rep I101 X) GenLoop.const

def difference (c : Construction) (l : c.Filling) : Loop :=
  (c.included l).symm.trans c.mixed

def sphere (c : Construction) (l : c.Filling) : Rep (Fin 102) X :=
  GenLoop.fromLoop 0 (c.difference l)

def x (c : Construction) (l : c.Filling) : Pi102 := cl (c.sphere l)

/-- Path form of the comparison after pulling back along the Moore pinch.
The characteristic nullhomotopy in X agrees, up to relative homotopy,
with the filling in ΣA followed by the comparison loop. -/
theorem comparison (c : Construction) (l : c.Filling) :
    ((c.included l).trans (GenLoop.toLoop 0 (c.sphere l))).Homotopic c.mixed := by
  rw [sphere, GenLoop.to_from, difference]
  exact (Path.Homotopic.trans_assoc _ _ _).symm.trans
    (((Path.Homotopic.trans_symm _).hcomp (Path.Homotopic.refl _)).trans
      (Path.Homotopic.refl_trans _))

/-- The suspension of P¹⁰²(8) in the paper. -/
abbrev Extension8 (c : Construction) (l : c.Filling) :=
  Extension (0 : Fin 102) 3 (c.sphere l)

theorem extends_iff (c : Construction) (l : c.Filling) :
    Nonempty (c.Extension8 l) ↔ c.x l ^ 8 = 1 :=
  extension_iff (0 : Fin 102) 3 (c.sphere l)

/-- The existential step needs neither an upper exponent bound nor the
order of the identity map. -/
theorem witness_of_no_extension (c : Construction)
    (h : ∀ l : c.Filling, c.Extension8 l → False) : WitnessGoal := by
  obtain ⟨l⟩ := c.toBracket.fill
  refine ⟨c.x l, fun he => ?_⟩
  obtain ⟨e⟩ := (c.extends_iff l).mpr he
  exact h l e

end Construction
end Barratt.Sphere

end

/-! The projected comparison sphere is null. The only geometric datum
needed for this is a relative lift of the mixed cone into the homotopy
fiber. The other filling is killed strictly by the Moore pinch. -/

noncomputable section
namespace Barratt.Sphere

open CubeMap
open scoped unitInterval

theorem pinch_post (g : Rep I101 SigmaA) :
    post pinch (post inclusion g) = GenLoop.const :=
  GenLoop.ext _ _ fun _ => pinch_inclusion _

def project {b : Bracket} (f : b.Mixed) :
    Path (GenLoop.const : Rep I101 Q) GenLoop.const :=
  (f.map (post pinch).continuous).cast (pinch_post _).symm (post_const _).symm

theorem project_included (b : Bracket) (l : b.Filling) :
    project (b.included l) = Path.refl _ := by
  apply Path.ext
  exact funext fun t => pinch_post (l t)

namespace Construction

/-- Relative lift in the homotopy fiber of the pinch, in cubical coordinates.
The two faces at the ends of the mixed nullhomotopy are constant paths. -/
structure FiberLift (c : Construction) where
  contraction : C(I × I, Rep I101 Q)
  start : ∀ t, contraction (0,t) = post pinch (c.mixed t)
  finish : ∀ t, contraction (1,t) = GenLoop.const
  first : ∀ s, contraction (s,0) = GenLoop.const
  last : ∀ s, contraction (s,1) = GenLoop.const

theorem project_mixed {c : Construction} (h : c.FiberLift) :
    (project c.mixed).Homotopic (Path.refl _) := by
  refine ⟨{ toContinuousMap := h.contraction
            map_zero_left := h.start
            map_one_left := h.finish
            prop' := ?_ }⟩
  intro s t ht
  rcases ht with ht | ht
  · subst t
    exact (h.first s).trans (project c.mixed).source.symm
  · change t = 1 at ht
    subst t
    exact (h.last s).trans (project c.mixed).target.symm

theorem projected_loop (c : Construction) (l : c.Filling) :
    GenLoop.toLoop 0 (post pinch (c.sphere l)) =
      (project (c.included l)).symm.trans (project c.mixed) := by
  have hn : GenLoop.toLoop 0 (post pinch (c.sphere l)) =
      ((GenLoop.toLoop 0 (c.sphere l)).map (post pinch).continuous).cast
        (post_const _).symm (post_const _).symm := rfl
  rw [hn, sphere, GenLoop.to_from, difference, Path.map_trans]
  rfl

theorem pinched_null {c : Construction} (h : c.FiberLift) (l : c.Filling) :
    cl (post pinch (c.sphere l)) = 1 := by
  apply Quotient.sound
  change GenLoop.Homotopic (post pinch (c.sphere l)) GenLoop.const
  apply GenLoop.homotopicFrom 0
  rw [projected_loop, project_included]
  exact (Path.Homotopic.refl_trans _).trans (project_mixed h)

end Construction
end Barratt.Sphere

end
