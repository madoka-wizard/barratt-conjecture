import Barratt.Comparison.Target
import Barratt.Comparison.Survival
import Barratt.Comparison.Gap
import Barratt.Comparison.Transfer
import Barratt.James.Power
import Barratt.James.Edge
import Barratt.Samelson.Model
import Barratt.Samelson.Laws

section

/-!
# The mapping cone argument of Proposition 4

This file separates the algebra of the Adams pages from the geometric
comparison maps. `Geometry` lists the external input. In particular it
does not assume the differential on ξ, its value on ζ, or the failure of
any class with a specified transfer coefficient to survive.

The indices for a page are (r,s,t), with stem t−s. The zero and successor
maps are indexed by the same bidegree as their argument. A successor needs
a cycle, and exactness supplies a homogeneous preimage if a nonzero class
dies. Only the part of the abutment in stem 103 is needed.
-/

namespace Barratt.Differential

open Barratt.Square (Vector Primitive xi zeta transfer)
open Barratt.Target (ModBoundaries classOf target)

/-- Local spectral sequence data, including the first quadrant condition
via natural number indices. We use only the kernel-to-image direction of
the homology description of the next page. -/
structure Pages where
  E : Nat → Nat → Nat → Type
  zero : {r s t : Nat} → E r s t
  d : {r s t : Nat} → E r s t → E r (s+r) (t+r-1)
  d_zero : ∀ {r s t}, d (zero (r := r) (s := s) (t := t)) = zero
  next : {r s t : Nat} → (x : E r s t) → d x = zero → E (r+1) s t
  exactness : ∀ {r s t} (x : E r s t) (h : d x = zero), 2 ≤ r → x ≠ zero → next x h = zero →
    ∃ (i j : Nat) (y : E r i j), i+r = s ∧ j+r-1 = t ∧ HEq (d y) x

abbrev Trace (P : Pages) := ∀ r, P.E r 2 105

/-- A stable class and its representatives in filtration two. The trace
may become zero, for instance on passing to a cofiber. Entries for r < 2
are ignored. The last field is the implication from convergence we use. -/
structure Convergence extends Pages where
  stable : Type
  null : stable
  represents : stable → Trace toPages → Prop
  cycles : ∀ {u x}, represents u x → ∀ r, 2 ≤ r → d (x r) = zero
  coherent : ∀ {u x} (h : represents u x) (r) (hr : 2 ≤ r),
    next (x r) (cycles h r hr) = x (r+1)
  converges : ∀ {u x}, represents u x → (∀ r, 2 ≤ r → x r ≠ zero) → u ≠ null

/-- If a filtration-two class represents zero in the abutment, its only
possible incoming differential is d₂. This argument uses all pages, with
no finite cutoff assumption. -/
theorem must_be_hit (C : Convergence) (x : Trace C.toPages)
    (h : C.represents C.null x) (hne : x 2 ≠ C.zero) :
    ∃ y : C.E 2 0 104, C.d y = x 2 := by
  apply Classical.byContradiction
  intro nohit
  refine C.converges h ?_ rfl
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r+1 = 2
    · rwa [hr0]
    · have hprev : 2 ≤ r := by omega
      intro he
      rw [← C.coherent h r hprev] at he
      obtain ⟨i, j, y, hi, hj, hy⟩ :=
        C.exactness (x r) (C.cycles h r hprev) hprev (ih hprev) he
      have hr' : r = 2 := by omega
      have hi' : i = 0 := by omega
      have hj' : j = 104 := by omega
      subst r i j
      exact nohit ⟨y, eq_of_heq hy⟩

/-- The bottom inclusion of the two-cell cone sends a representing trace
to a representing trace. This is the naturality input at the abutment. -/
structure Inclusion (S C : Convergence) where
  stable : S.stable → C.stable
  page : ∀ r, S.E r 2 105 → C.E r 2 105
  natural : ∀ {u x}, S.represents u x → C.represents (stable u) (fun r => page r (x r))

/-- Product of two cells in the six coordinates of the extended square. -/
def pair (x y : Square.Cell) : Vector :=
  Square.coordinates fun z => decide (Square.product x y = z)

/-- The upper cells in the two slot maps F and G, in that order. -/
theorem top_slots : pair .t .u + pair .l .r = xi := by decide

/-- The middle coordinates of δ are (1,−1). Both become 1 in the field
of two elements, and the two mixed products cancel. -/
theorem delta_slots :
    pair .l .l + pair .l .r + pair .r .l + pair .r .r = zeta := by decide

/-- External data from the paper. `sphere` is the bottom S⁹⁷ and `cone`
is S⁹⁷ with a 104-cell attached by ν². The geometric comparison uses the
two slot maps, and the interchange path on the bottom cell gives Q⁴⁹u.
The map on targets is taken into the ambient quotient modulo boundaries.
We only use d₂ on primitive inputs, so its extension outside that subspace
is immaterial. -/
structure Geometry where
  sphere : Convergence
  cone : Convergence
  inc : Inclusion sphere cone
  nuSquared : sphere.stable
  hSquared : Trace sphere.toPages
  detected : sphere.represents nuSquared hSquared
  attachment : inc.stable nuSquared = cone.null
  top : cone.E 2 0 104
  split_top : ∀ y : cone.E 2 0 104, y = cone.zero ∨ y = top
  toSource : cone.E 2 0 104 → Vector
  toTarget : cone.E 2 2 105 → ModBoundaries
  toTarget_zero : toTarget cone.zero = 0
  slots : toSource top = pair .t .u + pair .l .r
  interchange : toTarget (inc.page 2 (hSquared 2)) = classOf target
  d₂ : Vector → ModBoundaries
  naturality : ∀ y, d₂ (toSource y) = toTarget (cone.d y)
  additive : ∀ v w, Primitive v → Primitive w → d₂ (v+w) = d₂ v + d₂ w
  stable104 : Type
  hurewicz : stable104 → Vector
  deltaSquare : stable104
  smash : hurewicz deltaSquare =
    pair .l .l + pair .l .r + pair .r .l + pair .r .r

/-- Supplied by lifting a sphere through the coefficient comparison
and applying the same exact couple as for the transfer lift. -/
def Geometry.Spherical (g : Geometry) : Prop :=
  ∀ f, g.d₂ (g.hurewicz f) = 0

theorem cone_differential (g : Geometry) :
    g.cone.d g.top = g.inc.page 2 (g.hSquared 2) := by
  have h := g.inc.natural g.detected
  rw [g.attachment] at h
  have hne : g.inc.page 2 (g.hSquared 2) ≠ g.cone.zero := by
    intro he
    apply Target.class_nonzero
    rw [← g.interchange, he, g.toTarget_zero]
  obtain ⟨y, hy⟩ := must_be_hit g.cone _ h hne
  change g.cone.d y = g.inc.page 2 (g.hSquared 2) at hy
  rcases g.split_top y with hy0 | hytop
  · rw [hy0, g.cone.d_zero] at hy
    exact False.elim (hne hy.symm)
  · rwa [hytop] at hy

theorem d₂_xi (g : Geometry) : g.d₂ xi = classOf target := by
  rw [← top_slots, ← g.slots, g.naturality, cone_differential, g.interchange]

theorem d₂_zeta (g : Geometry) (spherical : g.Spherical) : g.d₂ zeta = 0 := by
  rw [← delta_slots, ← g.smash]
  exact spherical _

theorem forced_value (g : Geometry) (spherical : g.Spherical) (v : Vector)
    (hp : Primitive v) (ht : transfer v = 1) : g.d₂ v = classOf target := by
  rcases Square.classify v hp ht with rfl | rfl
  · exact d₂_xi g
  · have hx : Primitive xi := (Square.primitive_span _).mpr (.inr (.inl rfl))
    have hz : Primitive zeta := (Square.primitive_span _).mpr (.inr (.inr (.inl rfl)))
    rw [g.additive xi zeta hx hz, d₂_xi, d₂_zeta g spherical, Target.add_zero]

theorem obstruction (g : Geometry) (spherical : g.Spherical) (v : Vector) (hp : Primitive v)
    (ht : transfer v = 1) (hs : g.d₂ v = 0) : False :=
  Target.class_nonzero ((forced_value g spherical v hp ht).symm.trans hs)

end Barratt.Differential

end

section

/-!
The stable obstruction. These data are fixed *before* any particular map
out of the Moore space is chosen. The theorem below excludes a specific
configuration of two James projections, even in an abstract diagram.
-/

namespace Barratt

structure Stable where
  t : Transfer.Setup
  gap : Gap.Tower t.A
  sameFiltration : ∀ s a, gap.F s a ↔ t.F s a
  geom : Differential.Geometry
  couple : Survival.Couple t.V Square.Vector Target.ModBoundaries Square.Primitive geom.d₂
  unitT : geom.stable104 → t.V
  unit_natural : ∀ x, couple.image (unitT x) = geom.hurewicz x
  transfer_natural : ∀ v, Square.transfer (couple.image v) = t.coeff v

namespace Stable

theorem spherical (s : Stable) : s.geom.Spherical := by
  intro f
  rw [← s.unit_natural]
  exact (Survival.survives s.couple _).2

/-- No third-cofiber class in degree 104 has the indicated coefficient. -/
theorem obstruction (s : Stable) (v : s.t.V) : s.t.coeff v ≠ 1 := by
  intro h
  obtain ⟨hp, hd⟩ := Survival.survives s.couple v
  exact Differential.obstruction s.geom s.spherical (s.couple.image v) hp
    ((s.transfer_natural v).trans h) hd

theorem no_pair (s : Stable) (g : s.t.G) (h : s.gap.lifts (s.t.r₁ g)) :
    s.t.w12 (s.t.r₂ g) ≠ 1 := by
  have ha := (s.sameFiltration 4 _).mp (Gap.filtration s.gap _ h)
  obtain ⟨v, hv⟩ := Transfer.lift s.t (s.t.r₁ g) (s.t.r₂ g) ⟨g, rfl, rfl⟩ ha
  exact fun h₁ => s.obstruction v (hv.trans h₁)

theorem incompatible (s : Stable) (g : s.t.G) (p : James.Data)
    (lift : s.gap.lifts (s.t.r₁ g)) (hw : s.t.w12 (s.t.r₂ g) = James.w12 p) : False :=
  s.no_pair g lift (hw.trans (James.w12_eq_one _))

end Stable
end Barratt

end

/-!
# Reduction of the witness theorem to geometric inputs

The three ingredients are intentionally separate.
* The mixed construction gives an odd class in the kernel of J(q).
* The stable calculation forces every eight-torsion class in that kernel
  to have even coefficient.
* The comparison with ΩX carries the actual glued sphere to the odd class.

James identification, the stable diagram, and the geometric realization
of the word formulas are parameters. There is no unconditional theorem of
existence in this file. The definitions of X and π₁₀₂ are in Space.lean.
-/

noncomputable section
namespace Barratt
open CubeMap Sphere
open Reduced (J)

/-- The indicated fragment of the natural equivalence ΩΣ ≃ J, on π₁₀₁. -/
structure JamesIso where
  atY : Group101 (loops X) ≃* JGroup
  atTop : Group101 (loops Q) ≃* Group101 (J TopA)
  natural : ∀ a, jq (atY a) = atTop (induced I101 (loopMap pinch) a)

def JamesIso.toJames (j : JamesIso) : Pi102 →* JGroup :=
  j.atY.toMonoidHom.comp (adjointHom X)

theorem JamesIso.kernel (j : JamesIso) (x : Pi102) (h : pinchStar x = 1) :
    jq (j.toJames x) = 1 := by
  change jq (j.atY (adjointHom X x)) = 1
  change induced (Fin 102) pinch x = 1 at h
  rw [j.natural, adjoint_natural, h, map_one, map_one]

/-- Word coordinates of Hurewicz images in degree 101, as integral lifts. -/
abbrev Bottom := JGroup → James.Word → Int

def test (b : Bottom) (z : JGroup) : Int := b z James.ccab % 2

/-- Relative coefficients of Moore extensions. Gluing along a common
bottom is additive on the top cell. The mixed calculation is the tensor
algebra formula for the commutator applied to the four terms of Φ.
In particular its value at ccab is proved by enumeration in James.lean. -/
structure MixedHomology (j : JamesIso) (b : Bottom) (c : Sphere.Construction) where
  relative : c.Mixed → James.Word → Int
  fromA : ∀ l z, James.Letter.b ∈ James.letters z → relative (c.included l) z % 2 = 0
  glue : ∀ (l : c.Filling) (g : SphereMap) (p : c.Mixed),
    ((c.included l).trans (GenLoop.toLoop 0 g)).Homotopic p →
    ∀ z, James.total (James.letters z) = 101 →
      (b (j.toJames (cl g)) z - relative p z + relative (c.included l) z) % 2 = 0
  tensor : ∀ z, James.total (James.letters z) = 101 →
    relative c.mixed z % 2 = (James.hits z).length % 2

theorem MixedHomology.odd {j : JamesIso} {b : Bottom} {c : Sphere.Construction}
    (m : MixedHomology j b c) (l : c.Filling) : test b (j.toJames (c.x l)) = 1 := by
  have ha := m.fromA l James.ccab (by decide)
  have hg := m.glue l (c.sphere l) _ (c.comparison l) _ James.bottom_degree
  have ht := m.tensor _ James.bottom_degree
  rw [James.one_hit] at ht
  simp only [List.length_cons, List.length_nil] at ht
  change b (j.toJames (cl (c.sphere l))) James.ccab % 2 = 1
  omega

/-- No hypothesis about the stable Adams spectral sequence occurs here. -/
theorem odd_in_kernel {j : JamesIso} {b : Bottom} {c : Sphere.Construction}
    (h : c.FiberLift) (m : MixedHomology j b c) :
    ∃ x : Pi102, pinchStar x = 1 ∧ test b (j.toJames x) = 1 := by
  obtain ⟨l⟩ := c.toBracket.fill
  exact ⟨c.x l, pinchStar_x h l, m.odd l⟩

/-- Data for all maps on P¹⁰²(8). The three laws concern the homology
diagonal, the cellular chain map and the AHSS, respectively. -/
structure Words where
  top : MooreMap → James.Word → Int
  bottom : Bottom
  primitive : ∀ f, James.evaluate (top f) James.diagonal % 4 = 0
  cellular : ∀ f, (4 * James.evaluate (top f) James.bockstein -
                    8 * bottom (cl (restrictBottom f)) James.ccab) % 16 = 0
  ahss : ∀ f, Edge.Input (top f)

def Words.projection (w : Words) (f : MooreMap) : James.Projection where
  top := w.top f
  bottom := w.bottom (cl (restrictBottom f))
  primitive := w.primitive f
  cellular := w.cellular f
  edge_cycle := Edge.edge_cycle (w.ahss f)

/-- Duality on the first projection and the James formula on the second.
The map to the top cell of (S/8) ∧ W factors through the pinched bottom
restriction. The last field is cellular exactness at the 56-skeleton. -/
structure Comparison (s : Stable) (w : Words) where
  toClass : Domain.Map (J W) → s.t.G
  projection : ∀ f, s.t.w12 (s.t.r₂ (toClass (jamesMap f))) =
    (James.evaluate (w.top f) Reduced.pairProject % 2).toNat
  topGroup : Type
  zero : topGroup
  collapse57 : s.t.A → topGroup
  onPinch : Group101 (J (TopA.smash TopA)) → topGroup
  preserves_zero : onPinch 1 = zero
  factorization : ∀ g, collapse57 (s.t.r₁ (toClass g)) = onPinch (both g)
  exactness : ∀ a, collapse57 a = zero → s.gap.lifts a

theorem Comparison.even_on_extension {s : Stable} {w : Words} (u : Comparison s w)
    (f : MooreMap) (hq : jq (cl (restrictBottom f)) = 1) :
    test w.bottom (cl (restrictBottom f)) = 0 := by
  have hl : s.gap.lifts (s.t.r₁ (u.toClass (jamesMap f))) := by
    apply u.exactness
    rw [u.factorization, both_null f hq, u.preserves_zero]
  have h := s.no_pair (u.toClass (jamesMap f)) hl
  rw [u.projection, Reduced.project_eq] at h
  have hp := James.coefficient (w.projection f)
  change James.evaluate (w.top f) James.project % 2 = test w.bottom (cl (restrictBottom f)) at hp
  omega

/-- Every class killed by eight and J(q) satisfies the parity constraint.
This statement uses neither the mixed map nor the James equivalence. -/
theorem Comparison.even_on_kernel_eight {s : Stable} {w : Words} (u : Comparison s w)
    (x : JGroup) (hq : jq x = 1) (hx : x ^ 8 = 1) : test w.bottom x = 0 := by
  obtain ⟨g, rfl⟩ : ∃ g : Rep I101 (J Y), cl g = x := Quotient.exists_rep x
  obtain ⟨e⟩ := (extension_iff dir 3 g).mpr hx
  have hr := restrict_extension e
  rw [← hr] at hq ⊢
  exact u.even_on_extension e.map hq

theorem obstruction_in_X {s : Stable} {w : Words} (u : Comparison s w) (j : JamesIso)
    (x : Pi102) (hq : pinchStar x = 1) (ht : test w.bottom (j.toJames x) = 1) :
    x ^ 8 ≠ 1 := by
  intro hx
  have hh : j.toJames x ^ 8 = 1 := by rw [← map_pow, hx, map_one]
  exact one_ne_zero (ht.symm.trans (u.even_on_kernel_eight _ (j.kernel x hq) hh))

theorem eight_ne_one_of_geometry (s : Stable) (w : Words) (u : Comparison s w) (j : JamesIso)
    (c : Sphere.Construction) (h : c.FiberLift) (m : MixedHomology j w.bottom c)
    (l : c.Filling) : c.x l ^ 8 ≠ 1 :=
  obstruction_in_X u j _ (pinchStar_x h l) (m.odd l)

theorem no_extension (s : Stable) (w : Words) (u : Comparison s w) (j : JamesIso)
    (c : Sphere.Construction) (h : c.FiberLift) (m : MixedHomology j w.bottom c)
    (l : c.Filling) (e : c.Extension8 l) : False :=
  eight_ne_one_of_geometry s w u j c h m l ((c.extends_iff l).mp ⟨e⟩)

/-- Main reduction, deliberately with all geometric parameters visible. -/
theorem exists_witness_of_geometry (s : Stable) (w : Words) (u : Comparison s w)
    (j : JamesIso) (c : Sphere.Construction) (h : c.FiberLift) (m : MixedHomology j w.bottom c) :
    ∃ x : HomotopyGroup.Pi 102 X.carrier X.pt, x ^ 8 ≠ 1 := by
  obtain ⟨x, hq, ht⟩ := odd_in_kernel h m
  exact ⟨x, obstruction_in_X u j x hq ht⟩

end Barratt

end

/-!
# Realizing the sphere and the two-parameter lift

This version of the witness theorem derives the bracket identities, the
two symmetries, the mixed extension and the relative contraction. The
comparison between a strict group model and loops is input, as are the
homology calculations and the stable comparison.
-/
noncomputable section
namespace Barratt

open Samelson Sphere CubeMap

namespace GroupModel
attribute [local instance] A_compact A_t2
variable (r : GroupModel)

def evaluate : Classes r.G →* BottomGroup :=
  (Pointwise.evalHom Glue.axes SigmaA).comp (induced Phi.N r.eA)

theorem evaluate_value (f : In Phi.Four r.G) :
    r.evaluate (value f) = cl (Glue.run (Based.thenMap f r.eA)) := rfl

def bracket : Bracket where
  ell := Glue.run r.baseMap
  l34 := r.evaluate (value (L34 r.a))
  lBoth := r.evaluate (value (Based.thenMap Phi.outer (L r.a r.a)))
  m := r.evaluate (value (M r.a))
  mSwap := r.evaluate (value (Based.thenMap Phi.inner (M r.a)))
  antiL := by rw [antiL,map_inv]
  fixedL := by rw [fixed_outer]; rfl
  jacobi := by rw [jacobi,map_mul,map_inv]; rfl
  antiM := by rw [antiM,map_inv]
  fixedM := by rw [fixed_inner]

def construction : Sphere.Construction :=
  Glue.build r.bracket r.baseMap r.mixedMap rfl r.on_face

def lift : r.construction.FiberLift :=
  Glue.lift r.bracket r.baseMap r.mixedMap rfl r.on_face r.contract
    r.contract_start r.contract_finish r.contract_fixed

theorem bottom_four : cl (Glue.run r.baseMap) ^ 4 = 1 := r.bracket.four

theorem contains_sphere : Nonempty r.construction.Filling := r.bracket.fill

theorem projected (l : r.construction.Filling) :
    pinchStar (r.construction.x l) = 1 := pinchStar_x r.lift l

/-- Only the mod-two calculation is needed here, independently of the
obstruction for eight-torsion. -/
theorem odd (j : JamesIso) (b : Bottom) (m : MixedHomology j b r.construction) :
    ∃ x : Pi102, pinchStar x = 1 ∧ test b (j.toJames x) = 1 :=
  odd_in_kernel r.lift m

end GroupModel

theorem exists_witness_of_model (r : GroupModel) (s : Stable) (w : Words)
    (u : Comparison s w) (j : JamesIso) (m : MixedHomology j w.bottom r.construction) :
    ∃ x : HomotopyGroup.Pi 102 X.carrier X.pt, x ^ 8 ≠ 1 :=
  exists_witness_of_geometry s w u j r.construction r.lift m

end Barratt

end
