import Barratt.Sphere.ActualFiber
import Barratt.Comparison.Witness

/-! Common interface for the geometric comparison of two fillings.
The canonical instance uses ordinary loops and is constructed here
without any parameter from a strict group model. -/
noncomputable section
namespace Barratt

structure Assembly where
  bracket : Sphere.Bracket
  baseMap : Phi.Four.Map (loops SigmaA)
  mixedMap : Phi.Mixed.Map (loops X)
  initial : bracket.ell = Glue.run baseMap
  on_face : ∀ z, mixedMap.f (Phi.attach.f z) = (loopMap inclusion).f (baseMap.f z)
  lift : (Glue.build bracket baseMap mixedMap initial on_face).FiberLift

namespace Assembly
variable (r : Assembly)

def construction : Sphere.Construction :=
  Glue.build r.bracket r.baseMap r.mixedMap r.initial r.on_face

theorem contains_sphere : Nonempty r.construction.Filling := r.bracket.fill

theorem projected (l : r.construction.Filling) :
    pinchStar (r.construction.x l) = 1 := pinchStar_x r.lift l

end Assembly

def Actual.assembly : Assembly :=
  ⟨Actual.br,Actual.L,Actual.L',rfl,Actual.agree,Actual.lift⟩

def GroupModel.assembly (r : GroupModel) : Assembly :=
  ⟨r.bracket,r.baseMap,r.mixedMap,rfl,r.on_face,r.lift⟩

end Barratt

end

/-! Collapse the included loop space. Any map on the mixed smash which
is constant on the bottom fourfold smash reads a sphere on the cone of Φ.
In particular the value for the mixed commutator can be computed without
choosing the other filling λ. -/
noncomputable section
namespace Barratt.Relative

open CubeMap Sphere
open scoped unitInterval

def R := (loops X).collapse (Set.range (loopMap inclusion).f)

def quotient : (loops X).Map R :=
  ⟨⟨Quot.mk _, continuous_quot_mk⟩, rfl⟩

theorem kill (p : (loops SigmaA).carrier) :
    quotient.f ((loopMap inclusion).f p) = R.pt :=
  Quot.sound ⟨⟨p,rfl⟩,⟨_,(loopMap inclusion).base⟩⟩

def mixed (r : Assembly) : Phi.Mixed.Map R := Based.thenMap r.mixedMap quotient

theorem on_bottom (r : Assembly) (z : Phi.Four.carrier) :
    (mixed r).f (Phi.attach.f z) = R.pt :=
  (congrArg quotient.f (r.on_face z)).trans (kill _)

def t : I101 := Glue.axes none

def rest (y : I101 → I) (i : Phi.N) := y (Glue.axes (some i))

def cell {D : Based} (m : Phi.Mixed.Map D) (hm : ∀ z, m.f (Phi.attach.f z) = D.pt) :
    Rep I101 D := by
  refine ⟨⟨fun y => m.f (Phi.filling (y t) (rest y)), by unfold rest; fun_prop⟩, ?_⟩
  rintro y ⟨i,hi⟩
  change m.f (Phi.filling (y t) (rest y)) = _
  obtain ⟨j,rfl⟩ := Glue.axes.surjective i
  cases j with
  | none =>
    change y t = 0 ∨ y t = 1 at hi
    rcases hi with h | h
    · rw [h,Path.source, ← post_repeat]
      exact hm _
    · rw [h,Path.target]
      exact m.base
  | some j =>
    rw [GenLoop.boundary (Phi.filling _) _ ⟨j,hi⟩]
    exact m.base

def image (r : Assembly) := cell (mixed r) (on_bottom r)

theorem read (r : Assembly) (y : I101 → I) :
    image r y = quotient.f (r.mixedMap.f (Phi.filling (y t) (rest y))) := rfl

theorem read_update (r : Assembly) (y : I101 → I) (s : I) :
    image r (Function.update y t s) = quotient.f (r.mixedMap.f (Phi.filling s (rest y))) := by
  have he : rest (Function.update y t s) = rest y := by
    funext j
    simp [rest,t]
  rw [read,Function.update_self,he]

def project : Pi102 →* Group101 R := (induced I101 quotient).comp (adjointHom X)

end Barratt.Relative

end

/-!
# Interchanging the cone parameter with the loop parameter

The change of roles of the two axes is a transposition of the domain
cube. It inverts the homotopy class and leaves the other hundred inputs
of the comparison map unchanged.
-/

noncomputable section
namespace Barratt.ExchangeAxis

open CubeMap Sphere
open scoped unitInterval

def i : Fin 102 := (Glue.axes none).val

theorem i_ne_zero : i ≠ 0 := (Glue.axes none).property

def swap (x : Rep (Fin 102) X) := Permute.pre (Equiv.swap 0 i) x

theorem inv (x : Rep (Fin 102) X) : cl (swap x) = (cl x)⁻¹ :=
  Turn.swap_class 0 i i_ne_zero.symm x

def replace (y : I101 → I) (u : I) : I101 → I := Function.update y (Glue.axes none) u

theorem replace_none (y : I101 → I) (u : I) : replace y u (Glue.axes none) = u :=
  Function.update_self _ _ _

theorem replace_some (y : I101 → I) (u : I) (j : Phi.N) :
    replace y u (Glue.axes (some j)) = y (Glue.axes (some j)) := by
  simp [replace]

theorem formula (x : Rep (Fin 102) X) (y : I101 → I) (u : I) :
    (adjoint (swap x) y : Path X.pt X.pt) u =
      GenLoop.toLoop 0 x (y (Glue.axes none)) (replace y u) := by
  rw [adjoint_apply, swap, Permute.pre_apply, GenLoop.toLoop_apply]
  apply congrArg x
  funext k
  by_cases h₀ : k = 0
  · subst k
    simp only [Function.comp_apply, Equiv.swap_apply_left, Homeomorph.funSplitAt_symm_apply,
      dif_neg i_ne_zero]
    rfl
  by_cases hi : k = i
  · subst k
    simp only [Function.comp_apply, Equiv.swap_apply_right, Homeomorph.funSplitAt_symm_apply,
      dif_neg i_ne_zero]
    exact (replace_none y u).symm
  have hn : (⟨k,h₀⟩ : I101) ≠ Glue.axes none :=
    fun h => hi (congrArg Subtype.val h)
  simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h₀ hi,
    Homeomorph.funSplitAt_symm_apply, dif_neg h₀, replace, Function.update_of_ne hn]

end Barratt.ExchangeAxis

end

/-!
# Comparing the glued sphere in the relative target

Swapping the cone and loop coordinates inverts the sphere. The first
half of its adjoint is killed pointwise by the quotient. The second
half is precisely the top cell of the explicitly constructed extension.
-/
noncomputable section
namespace Barratt.Relative

open CubeMap Sphere ExchangeAxis
open scoped unitInterval

def line {D : Based} (g : Rep I101 D) (y : I101 → I) : Path D.pt D.pt where
  toFun u := g (replace y u)
  continuous_toFun := by unfold replace; fun_prop
  source' := g.property _ ⟨Glue.axes none,.inl (replace_none y 0)⟩
  target' := g.property _ ⟨Glue.axes none,.inr (replace_none y 1)⟩

private theorem pieces {T : Type} [TopologicalSpace T] {a b c : T}
    (p : Path a b) (q : Path b c) (s : I) :
    (p.trans q) s = if (s : ℝ) ≤ 1 / 2
      then p (Set.projIcc 0 1 zero_le_one (2 * s))
      else q (Set.projIcc 0 1 zero_le_one (2 * s - 1)) := rfl

variable (r : Assembly) (l : r.construction.Filling)

theorem slice_formula (y : I101 → I) :
    adjoint (swap (r.construction.sphere l)) y =
      (line (r.construction.difference l (y t)) y : (loops X).carrier) := by
  apply Path.ext
  funext u
  rw [ExchangeAxis.formula,Construction.sphere,GenLoop.to_from]
  rfl

theorem first_half (s : I) (y : I101 → I) :
    quotient.f (line ((r.construction.included l).symm s) y) = R.pt :=
  kill (line (l (unitInterval.symm s)) y)

theorem second_half (s : I) (y : I101 → I) :
    (line (r.construction.mixed s) y : (loops X).carrier) =
      r.mixedMap.f (Phi.filling s (rest y)) := by
  apply Path.ext
  funext u
  change Slice.eval Glue.axes (post r.mixedMap (Phi.filling s)) (replace y u) = _
  rw [Slice.eval_apply,replace_none]
  have hr : (fun j => replace y u (Glue.axes (some j))) = rest y :=
    funext (replace_some y u)
  rw [hr]
  rfl

theorem split_cube :
    post quotient (adjoint (swap (r.construction.sphere l))) =
      GenLoop.transAt t GenLoop.const (image r) := by
  apply GenLoop.ext
  intro y
  change quotient.f (adjoint (swap (r.construction.sphere l)) y) = _
  rw [slice_formula,Construction.difference,pieces]
  simp only [GenLoop.transAt,GenLoop.coe_copy]
  split
  · exact first_half r l _ _
  · rw [second_half,read_update]

/-- The sign is retained integrally, before any reduction modulo two. -/
theorem comparison : project (r.construction.x l) = (cl (image r))⁻¹ := by
  have he : project (cl (swap (r.construction.sphere l))) = cl (image r) := by
    change cl (post quotient (adjoint (swap (r.construction.sphere l)))) = _
    rw [split_cube]
    exact (HomotopyGroup.mul_spec (i := t) (p := image r) (q := GenLoop.const)).symm.trans
      (mul_one _)
  rw [ExchangeAxis.inv,map_inv] at he
  exact inv_eq_iff_eq_inv.mp he

theorem independent (l' : r.construction.Filling) :
    project (r.construction.x l) = project (r.construction.x l') :=
  (comparison r l).trans (comparison r l').symm

end Barratt.Relative

end
