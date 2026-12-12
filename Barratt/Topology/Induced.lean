import Barratt.Sphere.Fiber

/-! Functoriality of cubical homotopy groups for pointed continuous maps. -/
noncomputable section
namespace Barratt.CubeMap

variable {N : Type} [DecidableEq N] [Nonempty N] {D E : Based}

omit [Nonempty N] in
theorem post_mul (u : D.Map E) (i : N) (p q : Rep N D) :
    post u (GenLoop.transAt i p q) = GenLoop.transAt i (post u p) (post u q) := by
  apply GenLoop.ext
  intro t
  simp only [post, GenLoop.transAt, GenLoop.coe_copy, ContinuousMap.coe_mk,
    GenLoop.mk_apply, ContinuousMap.comp_apply, GenLoop.coe_coe]
  split <;> rfl

private def push (N : Type) (u : D.Map E) :
    HomotopyGroup N D.carrier D.pt → HomotopyGroup N E.carrier E.pt :=
  Quotient.map (post u) fun a b h =>
    ContinuousMap.HomotopicRel.comp_continuousMap (f₀ := a.val) (f₁ := b.val)
      (S := Cube.boundary N) h u.f

def induced (N : Type) [DecidableEq N] [Nonempty N] (u : D.Map E) :
    HomotopyGroup N D.carrier D.pt →* HomotopyGroup N E.carrier E.pt where
  toFun := push N u
  map_one' := congrArg cl (post_const u)
  map_mul' := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro p q
    let i := Classical.arbitrary N
    refine (congrArg (push N u) (HomotopyGroup.mul_spec (i := i) (p := p) (q := q))).trans ?_
    change cl (post u (GenLoop.transAt i q p)) = cl (post u p) * cl (post u q)
    rw [post_mul]
    exact (HomotopyGroup.mul_spec (i := i)).symm

@[simp] theorem induced_cl (u : D.Map E) (p : Rep N D) :
    induced N u (cl p) = cl (post u p) := rfl

end Barratt.CubeMap

namespace Barratt

noncomputable def pinchStar : Pi102 →* HomotopyGroup.Pi 102 Q.carrier Q.pt :=
  CubeMap.induced (Fin 102) pinch

theorem pinchStar_x {c : Sphere.Construction} (h : c.FiberLift) (l : c.Filling) :
    pinchStar (c.x l) = 1 :=
  Sphere.Construction.pinched_null h l

end Barratt
