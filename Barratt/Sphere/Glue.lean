import Barratt.Geometry.Phi
import Barratt.Loops.Family

/-!
# Gluing the mixed Moore filling to the comparison sphere

The coordinate carrying the fourth power is sent to the specified
direction of the 101-cube. Evaluation of the concrete filling of Φ
then starts at the required representative, with no change of homotopy
class needed on the attaching face. A nullhomotopy after the pinch,
relative to the unmixed inputs, gives the two-parameter lift.
-/

noncomputable section
namespace Barratt.Glue

open CubeMap Sphere
open scoped unitInterval

private def numbering : Option Phi.N ≃ I101 :=
  Fintype.equivOfCardEq (by rw [Fintype.card_option, Phi.dimension, Sphere.dimension])

def axes : Option Phi.N ≃ I101 :=
  numbering.trans (Equiv.swap (numbering (some Phi.i)) dir)

theorem axis : axes (some Phi.i) = dir := by simp [axes]

def run {D : Based} (u : Phi.Four.Map (loops D)) : Rep I101 D :=
  Slice.eval axes (post u Phi.phi)

private theorem eval_post {D E : Based} (u : D.Map E) (g : Rep Phi.N (loops D)) :
    Slice.eval axes (post (loopMap u) g) = post u (Slice.eval axes g) :=
  GenLoop.ext _ _ fun _ => rfl

variable (b : Bracket) (l : Phi.Four.Map (loops SigmaA)) (m : Phi.Mixed.Map (loops X))
  (hb : b.ell = run l)
  (hc : ∀ z, m.f (Phi.attach.f z) = (loopMap inclusion).f (l.f z))

include hb hc in
private theorem begin_face :
    Slice.eval axes (post m (Phi.filling 0)) = post inclusion b.start := by
  have he : post m (post Phi.attach Phi.phi) = post (loopMap inclusion) (post l Phi.phi) :=
    GenLoop.ext _ _ fun y => hc (Phi.phi y)
  have hr := Slice.eval_repeat axes Phi.i (post m (post Phi.attach Phi.phi))
  rw [axis] at hr
  rw [Path.source, post_repeat, ← hr, he, eval_post, Bracket.start, hb, post_repeat]
  rfl

def build : Construction where
  toBracket := b
  mixed := {
    toFun := fun s => Slice.eval axes (post m (Phi.filling s))
    continuous_toFun := by fun_prop
    source' := begin_face b l m hb hc
    target' := by rw [Path.target, post_const, Slice.eval_const] }

theorem build_apply (s : I) (y : I101 → I) :
    (build b l m hb hc).mixed s y = Slice.eval axes (post m (Phi.filling s)) y := rfl

private def family (H : C(I × Phi.Mixed.carrier,(loops Q).carrier))
    (hfix : ∀ s z, H (s,Phi.attach.f z) = (loops Q).pt) :
    C(I × I, Rep Phi.N (loops Q)) := by
  let F : C((I × I) × (Phi.N → I),(loops Q).carrier) :=
    ⟨fun p => H (p.1.1,Phi.filling p.1.2 p.2), by fun_prop⟩
  have bound (p : I × I) (y : Phi.N → I) (hy : y ∈ Cube.boundary Phi.N) :
      F.curry p y = (loops Q).pt := by
    change H (p.1,Phi.filling p.2 y) = _
    rw [GenLoop.boundary (Phi.filling p.2) y hy, ← Phi.attach.base, hfix]
  exact ⟨fun p => ⟨F.curry p, bound p⟩, F.curry.continuous.subtype_mk _⟩

def lift (H : C(I × Phi.Mixed.carrier,(loops Q).carrier))
    (h0 : ∀ z, H (0,z) = (loopMap pinch).f (m.f z))
    (h1 : ∀ z, H (1,z) = (loops Q).pt)
    (hfix : ∀ s z, H (s,Phi.attach.f z) = (loops Q).pt) :
    (build b l m hb hc).FiberLift where
  contraction := (Slice.eval axes).comp (family H hfix)
  start t := by
    have h : family H hfix (0,t) = post (loopMap pinch) (post m (Phi.filling t)) :=
      GenLoop.ext _ _ fun y => h0 (Phi.filling t y)
    rw [ContinuousMap.comp_apply, h, eval_post]
    rfl
  finish t := by
    have h : family H hfix (1,t) = GenLoop.const :=
      GenLoop.ext _ _ fun y => h1 (Phi.filling t y)
    rw [ContinuousMap.comp_apply, h, Slice.eval_const]
  first s := by
    have h : family H hfix (s,0) = GenLoop.const := by
      apply GenLoop.ext
      intro y
      change H (s,Phi.filling 0 y) = (loops Q).pt
      rw [Path.source, ← post_repeat]
      exact hfix s (repeatDouble Phi.i 2 Phi.phi y)
    rw [ContinuousMap.comp_apply, h, Slice.eval_const]
  last s := by
    have h : family H hfix (s,1) = GenLoop.const := by
      apply GenLoop.ext
      intro y
      change H (s,Phi.filling 1 y) = (loops Q).pt
      rw [Path.target, GenLoop.const_apply, ← Phi.attach.base, hfix]
    rw [ContinuousMap.comp_apply, h, Slice.eval_const]

end Barratt.Glue

end

/-! Identification of the four characteristic cubes, with the original
ordering (1,3),(2,4). The first Moore pinch supplies one extra axis. -/
noncomputable section
namespace Barratt.CellAxes

abbrev B := Fin 18 ⊕ Option Unit ⊕ Fin 4
abbrev A := Fin 18 ⊕ Unit ⊕ Fin 4
abbrev C := Fin 18 ⊕ Unit ⊕ Option (Fin 7)
abbrev J := (B ⊕ C) ⊕ (A ⊕ C)

def out : J → Option Phi.N
  | .inl (.inl (.inl i)) => some (.inl (.inl (.inl (some i))))
  | .inl (.inl (.inr (.inl none))) => none
  | .inl (.inl (.inr (.inl (some ())))) => some (.inl (.inl (.inl none)))
  | .inl (.inl (.inr (.inr i))) => some (.inl (.inr (some (.inl i))))
  | .inl (.inr (.inl i)) => some (.inl (.inl (.inr (some i))))
  | .inl (.inr (.inr (.inl ()))) => some (.inl (.inl (.inr none)))
  | .inl (.inr (.inr (.inr none))) => some (.inl (.inr none))
  | .inl (.inr (.inr (.inr (some i)))) => some (.inl (.inr (some (.inr i))))
  | .inr (.inl (.inl i)) => some (.inr (.inl (.inl (some i))))
  | .inr (.inl (.inr (.inl ()))) => some (.inr (.inl (.inl none)))
  | .inr (.inl (.inr (.inr i))) => some (.inr (.inr (some (.inl i))))
  | .inr (.inr (.inl i)) => some (.inr (.inl (.inr (some i))))
  | .inr (.inr (.inr (.inl ()))) => some (.inr (.inl (.inr none)))
  | .inr (.inr (.inr (.inr none))) => some (.inr (.inr none))
  | .inr (.inr (.inr (.inr (some i)))) => some (.inr (.inr (some (.inr i))))

def back : Option Phi.N → J
  | some (.inl (.inl (.inl (some i)))) => .inl (.inl (.inl i))
  | none => .inl (.inl (.inr (.inl none)))
  | some (.inl (.inl (.inl none))) => .inl (.inl (.inr (.inl (some ()))))
  | some (.inl (.inr (some (.inl i)))) => .inl (.inl (.inr (.inr i)))
  | some (.inl (.inl (.inr (some i)))) => .inl (.inr (.inl i))
  | some (.inl (.inl (.inr none))) => .inl (.inr (.inr (.inl ())))
  | some (.inl (.inr none)) => .inl (.inr (.inr (.inr none)))
  | some (.inl (.inr (some (.inr i)))) => .inl (.inr (.inr (.inr (some i))))
  | some (.inr (.inl (.inl (some i)))) => .inr (.inl (.inl i))
  | some (.inr (.inl (.inl none))) => .inr (.inl (.inr (.inl ())))
  | some (.inr (.inr (some (.inl i)))) => .inr (.inl (.inr (.inr i)))
  | some (.inr (.inl (.inr (some i)))) => .inr (.inr (.inl i))
  | some (.inr (.inl (.inr none))) => .inr (.inr (.inr (.inl ())))
  | some (.inr (.inr none)) => .inr (.inr (.inr (.inr none)))
  | some (.inr (.inr (some (.inr i)))) => .inr (.inr (.inr (.inr (some i))))

theorem left : ∀ i, back (out i) = i
  | .inl (.inl (.inl _)) => rfl
  | .inl (.inl (.inr (.inl none))) => rfl
  | .inl (.inl (.inr (.inl (some ())))) => rfl
  | .inl (.inl (.inr (.inr _))) => rfl
  | .inl (.inr (.inl _)) => rfl
  | .inl (.inr (.inr (.inl ()))) => rfl
  | .inl (.inr (.inr (.inr none))) => rfl
  | .inl (.inr (.inr (.inr (some _)))) => rfl
  | .inr (.inl (.inl _)) => rfl
  | .inr (.inl (.inr (.inl ()))) => rfl
  | .inr (.inl (.inr (.inr _))) => rfl
  | .inr (.inr (.inl _)) => rfl
  | .inr (.inr (.inr (.inl ()))) => rfl
  | .inr (.inr (.inr (.inr none))) => rfl
  | .inr (.inr (.inr (.inr (some _)))) => rfl

theorem right : ∀ i, out (back i) = i
  | some (.inl (.inl (.inl (some _)))) => rfl
  | none => rfl
  | some (.inl (.inl (.inl none))) => rfl
  | some (.inl (.inr (some (.inl _)))) => rfl
  | some (.inl (.inl (.inr (some _)))) => rfl
  | some (.inl (.inl (.inr none))) => rfl
  | some (.inl (.inr none)) => rfl
  | some (.inl (.inr (some (.inr _)))) => rfl
  | some (.inr (.inl (.inl (some _)))) => rfl
  | some (.inr (.inl (.inl none))) => rfl
  | some (.inr (.inr (some (.inl _)))) => rfl
  | some (.inr (.inl (.inr (some _)))) => rfl
  | some (.inr (.inl (.inr none))) => rfl
  | some (.inr (.inr none)) => rfl
  | some (.inr (.inr (some (.inr _)))) => rfl

def axes : J ≃ Sphere.I101 := (Equiv.mk out back left right).trans Glue.axes

theorem dimension : Fintype.card J = 101 :=
  (Fintype.card_congr axes).trans Sphere.dimension

end Barratt.CellAxes

end
