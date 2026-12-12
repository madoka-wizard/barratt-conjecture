import Barratt.Sphere.Fiber
import Barratt.Geometry.Slot

/-!
# Moving the outer cube coordinate into the target

The loop coordinate is 0, and concatenation is performed in coordinate 1.
This keeps the degree-eight extension on the original 101-dimensional
bottom sphere of the paper.
-/

noncomputable section
namespace Barratt

open CubeMap Sphere
open scoped unitInterval Topology

abbrev loops (D : Based) : Based := ⟨Path D.pt D.pt, Path.refl D.pt⟩

variable {D : Based}

def slicing (g : Rep (Fin 102) D) (y : I101 → I) : Path D.pt D.pt where
  toFun t := GenLoop.toLoop 0 g t y
  continuous_toFun := by fun_prop
  source' := by rw [Path.source]; rfl
  target' := by rw [Path.target]; rfl

def adjoint (g : Rep (Fin 102) D) : Rep I101 (loops D) := by
  refine ⟨⟨slicing g, ?_⟩, ?_⟩
  · apply Path.continuous_uncurry_iff.1
    change Continuous (fun p : (I101 → I) × I => GenLoop.toLoop 0 g p.2 p.1)
    fun_prop
  · intro y hy
    apply Path.ext
    funext t
    exact (GenLoop.toLoop 0 g t).property _ hy

theorem adjoint_apply (g : Rep (Fin 102) D) (y : I101 → I) (t : I) :
    (adjoint g y : Path D.pt D.pt) t = g (Cube.insertAt 0 (t,y)) := rfl

theorem adjoint_const : adjoint (D := D) GenLoop.const = GenLoop.const := by
  apply GenLoop.ext
  intro y
  apply Path.ext
  rfl

private theorem insert_update (y : I101 → I) (t u : I) :
    Function.update (Cube.insertAt (0 : Fin 102) (t,y)) 1 u =
      Cube.insertAt 0 (t, Function.update y dir u) := by
  funext i
  by_cases hi : i = 0
  · subst i
    simp
  · simp [Function.update_apply, Homeomorph.funSplitAt_symm_apply, hi, dir,
      Subtype.ext_iff]

theorem adjoint_trans (g f : Rep (Fin 102) D) :
    adjoint (GenLoop.transAt 1 g f) = GenLoop.transAt dir (adjoint g) (adjoint f) := by
  apply GenLoop.ext
  intro y
  apply Path.ext
  funext t
  change (adjoint (GenLoop.transAt 1 g f) y : Path D.pt D.pt) t =
    (GenLoop.transAt dir (adjoint g) (adjoint f) y : Path D.pt D.pt) t
  rw [adjoint_apply]
  have h : Cube.insertAt (0 : Fin 102) (t,y) 1 = y dir := rfl
  simp only [GenLoop.transAt, GenLoop.coe_copy, h, insert_update]
  split <;> rfl

theorem continuous_adjoint : Continuous (adjoint (D := D)) := by
  refine Continuous.subtype_mk (f := fun g => (adjoint g).val) ?_ _
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply Path.continuous_uncurry_iff.1
  change Continuous (fun p : (Rep (Fin 102) D × (I101 → I)) × I =>
    p.1.1 (Cube.insertAt (0 : Fin 102) (p.2, p.1.2)))
  fun_prop

theorem adjoint_homotopic {g f : Rep (Fin 102) D} (h : GenLoop.Homotopic g f) :
    GenLoop.Homotopic (adjoint g) (adjoint f) := by
  obtain ⟨H⟩ := h
  let p : Path g f := {
    toFun := fun t => ⟨H.toContinuousMap.curry t, fun y hy =>
      (H.eq_fst t hy).trans (g.property y hy)⟩
    continuous_toFun := H.toContinuousMap.curry.continuous.subtype_mk _
    source' := GenLoop.ext _ _ (fun y => H.apply_zero y)
    target' := GenLoop.ext _ _ (fun y => H.apply_one y) }
  let q := p.map continuous_adjoint
  refine ⟨{ toFun := fun ty => q ty.1 ty.2
            continuous_toFun := by fun_prop
            map_zero_left := fun y => by simp
            map_one_left := fun y => by simp
            prop' := fun t y hy =>
              ((q t).property y hy).trans ((adjoint g).property y hy).symm }⟩

def adjointHom (D : Based) : HomotopyGroup (Fin 102) D.carrier D.pt →*
    HomotopyGroup I101 (loops D).carrier (loops D).pt where
  toFun := Quotient.map (adjoint (D := D)) (fun _ _ h => adjoint_homotopic h)
  map_one' := congrArg cl (adjoint_const (D := D))
  map_mul' x y := Quotient.inductionOn₂ x y fun p q => by
    refine Eq.trans (congrArg (Quotient.map (adjoint (D := D))
      (fun _ _ h => adjoint_homotopic h))
      (HomotopyGroup.mul_spec (i := (1 : Fin 102)) (p := p) (q := q))) ?_
    change cl (adjoint (GenLoop.transAt 1 q p)) = cl (adjoint p) * cl (adjoint q)
    rw [adjoint_trans]
    exact (HomotopyGroup.mul_spec (i := dir) (p := adjoint p) (q := adjoint q)).symm

theorem adjointHom_cl (g : Rep (Fin 102) D) :
    adjointHom D (cl g) = cl (adjoint g) := rfl

theorem adjoint_null (g : Rep (Fin 102) D) (h : cl g = 1) : cl (adjoint g) = 1 := by
  rw [← adjointHom_cl, h, map_one]

theorem adjoint_eight (g : Rep (Fin 102) D) (h : cl g ^ 8 = 1) :
    cl (adjoint g) ^ 8 = 1 := by
  rw [← adjointHom_cl, ← map_pow, h, map_one]

end Barratt

end

/-!
# Evaluation in an arbitrary distinguished coordinate

An equivalence of the indices specifies which coordinate evaluates the
loop. The other coordinates are the ones used for the Moore extension.
-/

noncomputable section
namespace Barratt.Slice

open CubeMap Sphere
open scoped unitInterval Topology

variable {N : Type} {D : Based}

private def raw (e : Option N ≃ I101) (g : Rep N (loops D)) : Rep I101 D := by
  refine ⟨⟨fun y => g (fun i => y (e (some i))) (y (e none)), by fun_prop⟩, ?_⟩
  rintro y ⟨i,hi⟩
  change g (fun j => y (e (some j))) (y (e none)) = D.pt
  obtain ⟨k,rfl⟩ := e.surjective i
  cases k with
  | none => rcases hi with h | h <;> rw [h] <;> simp
  | some k =>
    have hb := GenLoop.boundary g (fun j => y (e (some j))) ⟨k,hi⟩
    rw [hb]
    rfl

def eval (e : Option N ≃ I101) : C(Rep N (loops D), Rep I101 D) := by
  refine ⟨raw e, ?_⟩
  refine Continuous.subtype_mk (f := fun g : Rep N (loops D) => (raw e g).val) ?_ _
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Rep N (loops D) × (I101 → I) =>
    p.1 (fun j => p.2 (e (some j))) (p.2 (e none)))
  fun_prop

theorem eval_apply (e : Option N ≃ I101) (g : Rep N (loops D)) (y : I101 → I) :
    eval e g y = (g (fun i => y (e (some i))) : Path D.pt D.pt) (y (e none)) := rfl

theorem eval_const (e : Option N ≃ I101) :
    eval (D := D) e GenLoop.const = GenLoop.const :=
  GenLoop.ext _ _ (fun _ => rfl)

theorem eval_equal (e : Option N ≃ I101) {g f : Rep N (loops D)}
    (h : cl g = cl f) : cl (eval e g) = cl (eval e f) := by
  have hh : GenLoop.Homotopic g f := Quotient.exact h
  obtain ⟨H⟩ := hh
  let p : Path g f := {
    toFun := fun t => ⟨H.toContinuousMap.curry t, fun y hy =>
      (H.eq_fst t hy).trans (g.property y hy)⟩
    continuous_toFun := H.toContinuousMap.curry.continuous.subtype_mk _
    source' := GenLoop.ext _ _ (fun y => H.apply_zero y)
    target' := GenLoop.ext _ _ (fun y => H.apply_one y) }
  let q := p.map (eval e).continuous
  apply Quotient.sound
  change GenLoop.Homotopic (eval e g) (eval e f)
  refine ⟨{ toFun := fun ty => q ty.1 ty.2
            continuous_toFun := by fun_prop
            map_zero_left := fun y => by simp
            map_one_left := fun y => by simp
            prop' := fun t y hy =>
              ((q t).property y hy).trans ((eval e g).property y hy).symm }⟩

theorem eval_repeat [DecidableEq N] (e : Option N ≃ I101) (i : N) (g : Rep N (loops D)) :
    repeatDouble (e (some i)) 2 (eval e g) = eval e (repeatDouble i 2 g) := by
  apply GenLoop.ext
  intro y
  have h₁ (u : I) : Function.update y (e (some i)) u (e none) = y (e none) := by
    simp
  have h₂ (u : I) : (fun j => Function.update y (e (some i)) u (e (some j))) =
      Function.update (fun j => y (e (some j))) i u := by
    funext j
    simp [Function.update_apply]
  rw [Slot.repeatDouble_two, eval_apply, eval_apply, Slot.repeatDouble_two, h₁, h₂]

end Barratt.Slice

end
