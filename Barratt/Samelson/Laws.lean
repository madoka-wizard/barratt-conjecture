import Barratt.Topology.Unslice
import Barratt.Samelson.Bracket
import Barratt.Topology.Induced

/-!
# Pointwise operations and loop evaluation

In a topological group, multiply cubes after inserting a pause in
opposite halves of one coordinate. The pointwise product of the two
modified cubes is then the concatenation used by Mathlib.

Evaluation in a distinguished coordinate is a group homomorphism
for any target. The concatenation uses a different coordinate.
-/

noncomputable section
namespace Barratt.Pointwise

open CubeMap Sphere
open scoped unitInterval

variable {N : Type} [DecidableEq N] [Nonempty N]

section Group

variable {D : Based} [Group D.carrier] [IsTopologicalGroup D.carrier]

theorem cl_mul (hb : D.pt = 1) (a b c : Rep N D) (h : ∀ y, c y = a y * b y) :
    cl c = cl a * cl b := by
  let i := Classical.arbitrary N
  have ha : cl a = cl (GenLoop.transAt i GenLoop.const a) :=
    (mul_one (cl a)).symm.trans (HomotopyGroup.mul_spec (i := i))
  have hb' : cl b = cl (GenLoop.transAt i b GenLoop.const) :=
    (one_mul (cl b)).symm.trans (HomotopyGroup.mul_spec (i := i))
  obtain ⟨P⟩ : GenLoop.Homotopic a (GenLoop.transAt i GenLoop.const a) := Quotient.exact ha
  obtain ⟨Q⟩ : GenLoop.Homotopic b (GenLoop.transAt i b GenLoop.const) := Quotient.exact hb'
  refine Eq.trans ?_ (HomotopyGroup.mul_spec (i := i)).symm
  apply Quotient.sound
  change GenLoop.Homotopic c (GenLoop.transAt i b a)
  refine ⟨{ toFun := fun ty => P ty * Q ty
            continuous_toFun := P.continuous.mul Q.continuous
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro y
    rw [P.apply_zero, Q.apply_zero]
    exact (h y).symm
  · intro y
    rw [P.apply_one, Q.apply_one]
    change (GenLoop.transAt i GenLoop.const a y) * (GenLoop.transAt i b GenLoop.const y) =
      GenLoop.transAt i b a y
    simp only [GenLoop.transAt, GenLoop.coe_copy]
    split
    · exact (congrArg (· * _) hb).trans (one_mul _)
    · exact (congrArg (_ * ·) hb).trans (mul_one _)
  · intro t y hy
    exact (congrArg₂ (· * ·) (P.eq_fst t hy) (Q.eq_fst t hy)).trans (h y).symm

theorem cl_inv (hb : D.pt = 1) (a b : Rep N D) (h : ∀ y, b y = (a y)⁻¹) :
    cl b = (cl a)⁻¹ := by
  have h₀ : ∀ y, (GenLoop.const : Rep N D) y = a y * b y := by
    intro y
    rw [h, mul_inv_cancel]
    exact hb
  apply mul_left_cancel (a := cl a)
  rw [← cl_mul hb a b GenLoop.const h₀, mul_inv_cancel]
  rfl

end Group

omit [Nonempty N] in
theorem eval_trans {A : Based} (e : Option N ≃ I101) (i : N) (a b : Rep N (loops A)) :
    Slice.eval e (GenLoop.transAt i a b) =
      GenLoop.transAt (e (some i)) (Slice.eval e a) (Slice.eval e b) := by
  apply GenLoop.ext
  intro y
  have h₁ (u : I) : Function.update y (e (some i)) u (e none) = y (e none) := by simp
  have h₂ (u : I) : (fun j => Function.update y (e (some i)) u (e (some j))) =
      Function.update (fun j => y (e (some j))) i u := by
    funext j
    simp [Function.update_apply]
  rw [Slice.eval_apply]
  simp only [GenLoop.transAt, GenLoop.coe_copy, Slice.eval_apply, h₁, h₂]
  split <;> rfl

private def evaluate (e : Option N ≃ I101) (A : Based) :
    HomotopyGroup N (loops A).carrier (loops A).pt → HomotopyGroup I101 A.carrier A.pt :=
  Quotient.lift (fun g => cl (Slice.eval e g))
    (fun _ _ h => Slice.eval_equal e (Quotient.sound h))

def evalHom (e : Option N ≃ I101) (A : Based) :
    HomotopyGroup N (loops A).carrier (loops A).pt →* HomotopyGroup I101 A.carrier A.pt where
  toFun := evaluate e A
  map_one' := congrArg cl (Slice.eval_const (D := A) e)
  map_mul' x y := Quotient.inductionOn₂ x y fun p q => by
    let i := Classical.arbitrary N
    refine (congrArg (evaluate e A) (HomotopyGroup.mul_spec (i := i) (p := p) (q := q))).trans ?_
    change cl (Slice.eval e (GenLoop.transAt i q p)) =
      cl (Slice.eval e p) * cl (Slice.eval e q)
    rw [eval_trans]
    exact (HomotopyGroup.mul_spec (i := e (some i))).symm

@[simp] theorem evalHom_cl (e : Option N ≃ I101) (A : Based) (g : Rep N (loops A)) :
    evalHom e A (cl g) = cl (Slice.eval e g) := rfl

end Barratt.Pointwise

end

/-!
# Evaluation of the fourfold Samelson products on φ

The three identities on the ordinary product descend to the smash.
Evaluation on φ identifies the two permuted terms. This works for
every topological group and every based map from A into that group.
-/
noncomputable section
namespace Barratt.Samelson

open Slot CubeMap Balanced
attribute [local instance] A_compact A_t2
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

abbrev Classes (G : Type) [Group G] [TopologicalSpace G] := HomotopyGroup Phi.N G (1 : G)
def value (f : In Phi.Four G) : Classes G := cl (post f Phi.phi)

def neg (f : In Phi.Four G) : In Phi.Four G :=
  ⟨(f.f : C(Phi.Four.carrier,G))⁻¹, by
    change (f.f Phi.Four.pt)⁻¹ = (1 : G)
    rw [at_base, inv_one]⟩

def times (f g : In Phi.Four G) : In Phi.Four G :=
  ⟨(f.f : C(Phi.Four.carrier,G)) * g.f, by
    change f.f Phi.Four.pt * g.f Phi.Four.pt = (1 : G)
    rw [at_base, at_base, one_mul]⟩

theorem value_neg (f : In Phi.Four G) : value (neg f) = (value f)⁻¹ :=
  Pointwise.cl_inv (D := point G) rfl (post f Phi.phi) (post (neg f) Phi.phi) (fun _ => rfl)

theorem value_times (f g : In Phi.Four G) : value (times f g) = value f * value g :=
  Pointwise.cl_mul (D := point G) rfl (post f Phi.phi) (post g Phi.phi)
    (post (times f g) Phi.phi) (fun _ => rfl)

def pull (f : In Phi.Four G) : C(P A,G) := f.f.comp (π₄ A)

theorem equal (f g : In Phi.Four G) (h : (pull f).Homotopic (pull g)) :
    value f = value g := by
  obtain ⟨H⟩ := lift_homotopy (A := A) (B := A) (C := A) (D := A) f g h
  apply Quotient.sound
  change GenLoop.Homotopic (post f Phi.phi) (post g Phi.phi)
  refine ⟨{ toFun := fun p => H (p.1,Phi.phi p.2)
            continuous_toFun := by fun_prop
            map_zero_left := fun y => H.apply_zero _
            map_one_left := fun y => H.apply_one _
            prop' := fun t y hy => H.eq_fst t ?_ }⟩
  exact GenLoop.boundary Phi.phi _ hy

variable (u : In A G)

theorem pull_L : pull (L u u) = raw u u :=
  ContinuousMap.ext fun p => L_pack u u p

theorem pull_L34 : pull (L34 u) = raw34 u :=
  ContinuousMap.ext fun p => L34_pack u p

theorem pull_M : pull (M u) = rawM u :=
  ContinuousMap.ext fun p => M_pack u p

theorem antiL : value (Based.thenMap Phi.outer (L u u)) = (value (L34 u))⁻¹ := by
  rw [← value_neg]
  apply equal
  let f : C(desusp.sus.carrier,G) := u.f
  have he : pull (Based.thenMap Phi.outer (L u u)) =
      Cohen.L (CohenMaps.b f) (CohenMaps.a f) (CohenMaps.d f) (CohenMaps.c f) := by
    apply ContinuousMap.ext
    intro p
    change (L u u).f (Phi.outer.f (π₄ A p)) = _
    rw [outer_pack,L_pack]
    rfl
  change ContinuousMap.Homotopic _ (pull (L34 u))⁻¹
  rw [he,pull_L34]
  exact (CohenMaps.identities (A := desusp) f u.base).1

theorem jacobi : value (M u) = value (L u u) * (value (L34 u))⁻¹ := by
  rw [← value_neg, ← value_times]
  apply equal
  change ContinuousMap.Homotopic _ (pull (L u u) * (pull (L34 u))⁻¹)
  rw [pull_M,pull_L,pull_L34]
  exact (CohenMaps.identities (G := G) (A := desusp) u.f u.base).2

theorem antiM : value (Based.thenMap Phi.inner (M u)) = (value (M u))⁻¹ := by
  rw [← value_neg]
  apply equal
  apply Eq.rec (motive := fun g _ => ContinuousMap.Homotopic _ g)
    (ContinuousMap.Homotopic.refl _)
  apply ContinuousMap.ext
  intro p
  change (M u).f (Phi.inner.f (π₄ A p)) = ((M u).f (π₄ A p))⁻¹
  rw [inner_pack, M_pack, M_pack]
  exact Cohen.antiM _ _ _ _

omit [IsTopologicalGroup G] in
theorem fixed_outer (f : In Phi.Four G) :
    value (Based.thenMap Phi.outer f) = value f :=
  congrArg (induced Phi.N f) Phi.fixed_outer

omit [IsTopologicalGroup G] in
theorem fixed_inner (f : In Phi.Four G) :
    value (Based.thenMap Phi.inner f) = value f :=
  congrArg (induced Phi.N f) Phi.fixed_inner

theorem twice : value (L u u) ^ 2 = value (M u) := by
  rw [jacobi, ← antiL, fixed_outer, pow_two]

theorem four : value (L u u) ^ 4 = 1 := by
  have h : value (M u) = (value (M u))⁻¹ := (fixed_inner _).symm.trans (antiM u)
  calc
    value (L u u) ^ 4 = (value (L u u) ^ 2) ^ 2 := pow_mul _ 2 2
    _ = value (M u) * value (M u) := by rw [twice,pow_two]
    _ = 1 := (congrArg (value (M u) * ·) h).trans (mul_inv_cancel _)

end Barratt.Samelson

end
