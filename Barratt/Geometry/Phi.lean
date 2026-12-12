import Barratt.Geometry.DeltaCell
import Barratt.Geometry.Slot
import Barratt.Geometry.Double

/-! A compactly parametrized map of smash products, continuous in all variables. -/
noncomputable section
namespace Barratt

structure Family (T : Type) [TopologicalSpace T] (A B : Based) where
  f : C(T × A.carrier,B.carrier)
  base : ∀ t, f (t,A.pt) = B.pt

namespace Family
variable {T : Type} [TopologicalSpace T] [LocallyCompactSpace T] {A B D E : Based}
variable (u : Family T A D) (v : Family T B E)

private def raw : C((A.carrier × B.carrier) × T, (D.smash E).carrier) :=
  ⟨fun p => D.pair E (u.f (p.2,p.1.1),v.f (p.2,p.1.2)), by fun_prop⟩

omit [LocallyCompactSpace T] in
private theorem side (z : A.carrier × B.carrier) (h : z.1 = A.pt ∨ z.2 = B.pt)
    (t : T) : (raw u v).curry z t = (D.smash E).pt := by
  change D.pair E (u.f (t,z.1),v.f (t,z.2)) = _
  rcases h with h | h
  · rw [h, u.base, Based.pair_left]
  · rw [h, v.base, Based.pair_right]

private def descend : C((A.smash B).carrier,C(T,(D.smash E).carrier)) :=
  ⟨Quot.lift (raw u v).curry (by
    intro x y h
    exact ContinuousMap.ext fun t => (side u v x h.1 t).trans (side u v y h.2 t).symm),
   continuous_quot_lift _ (raw u v).curry.continuous⟩

def smash : Family T (A.smash B) (D.smash E) where
  f := ⟨fun p => descend u v p.2 p.1, by fun_prop⟩
  base t := side u v (A.pt,B.pt) (Or.inl rfl) t

theorem smash_pair (t : T) (x : A.carrier) (y : B.carrier) :
    (u.smash v).f (t,A.pair B (x,y)) = D.pair E (u.f (t,x),v.f (t,y)) := rfl

theorem smash_exchange (t : T) (z : (A.smash B).carrier) :
    (D.exchange E).f ((u.smash v).f (t,z)) =
      (v.smash u).f (t,(A.exchange B).f z) := by
  refine Quot.inductionOn z ?_
  intro p
  rfl

theorem smash_left (t : T) (h : ∀ x, u.f (t,x) = D.pt) (z : (A.smash B).carrier) :
    (u.smash v).f (t,z) = (D.smash E).pt := by
  refine Quot.inductionOn z ?_
  rintro ⟨a,b⟩
  change (u.smash v).f (t, A.pair B (a,b)) = _
  rw [smash_pair, h, Based.pair_left]

theorem smash_right (t : T) (h : ∀ x, v.f (t,x) = E.pt) (z : (A.smash B).carrier) :
    (u.smash v).f (t,z) = (D.smash E).pt := by
  refine Quot.inductionOn z ?_
  rintro ⟨a,b⟩
  change (u.smash v).f (t, A.pair B (a,b)) = _
  rw [smash_pair, h, Based.pair_right]

end Family
end Barratt

end

/-!
# The two factors of the comparison map

A block has two groups of 19 suspension variables and the 12 variables of δ.
The mixed block uses the cone in place of the first circle.
-/
noncomputable section
namespace Barratt.Block
open CubeMap Slot

open scoped unitInterval

abbrev V := T ⊕ T
abbrev K := V ⊕ Delta.D
abbrev B := A.smash A
abbrev C₁ := Y.smash A
def first : K := .inl (.inl none)
def axis : K := .inr none

theorem dimension : Fintype.card K = 50 := by simp [K, V, T, Delta.D, Delta.N]

def left : Family (V → I) HP2 A :=
  ⟨⟨fun p => arm (p.1 ∘ Sum.inl,p.2), by fun_prop⟩, fun _ => arm_base _⟩

def right : Family (V → I) HP2 A :=
  ⟨⟨fun p => arm (p.1 ∘ Sum.inr,p.2), by fun_prop⟩, fun _ => arm_base _⟩

def both := left.smash right

def firstCone : Family (I × (V → I)) HP2 Y :=
  ⟨⟨fun p => mixed ((p.1.1,p.1.2 ∘ Sum.inl),p.2), by fun_prop⟩, fun _ => mixed_base _ _⟩

def second : Family (I × (V → I)) HP2 A :=
  ⟨⟨fun p => arm (p.1.2 ∘ Sum.inr,p.2), by fun_prop⟩, fun _ => arm_base _⟩

def cone := firstCone.smash second

theorem boundary (v : V → I) (hv : v ∈ Cube.boundary V) (x : Equator.P.carrier) :
    both.f (v,x) = B.pt := by
  rcases Cube.boundary_sum_iff.mp hv with h | h
  · exact left.smash_left right v (arm_boundary _ h) x
  · exact left.smash_right right v (arm_boundary _ h) x

theorem cone_boundary (s : I) (v : V → I) (hv : v ∈ Cube.boundary V)
    (x : Equator.P.carrier) : cone.f ((s,v),x) = C₁.pt := by
  rcases Cube.boundary_sum_iff.mp hv with h | h
  · exact firstCone.smash_left second (s,v) (mixed_boundary s _ h) x
  · exact firstCone.smash_right second (s,v) (arm_boundary _ h) x

def block : Rep K B := by
  refine ⟨⟨fun y => both.f (y ∘ Sum.inl,Delta.delta (y ∘ Sum.inr)), by fun_prop⟩, ?_⟩
  intro y hy
  change both.f (y ∘ Sum.inl,Delta.delta (y ∘ Sum.inr)) = _
  rcases Cube.boundary_sum_iff.mp hy with h | h
  · exact boundary _ h _
  · rw [GenLoop.boundary Delta.delta _ h, both.base]

def fill : C(I,Rep K C₁) := by
  let F : C(I × (K → I),C₁.carrier) :=
    ⟨fun p => cone.f ((p.1,p.2 ∘ Sum.inl),Delta.delta (p.2 ∘ Sum.inr)), by fun_prop⟩
  have hb (s : I) (y : K → I) (hy : y ∈ Cube.boundary K) : F.curry s y = C₁.pt := by
    change cone.f ((s,y ∘ Sum.inl),Delta.delta (y ∘ Sum.inr)) = _
    rcases Cube.boundary_sum_iff.mp hy with h | h
    · exact cone_boundary _ _ h _
    · rw [GenLoop.boundary Delta.delta _ h, cone.base]
  exact ⟨fun s => ⟨F.curry s, hb s⟩, F.curry.continuous.subtype_mk _⟩

def j : B.Map C₁ := Based.smashRight inc A

theorem fill_one (y : K → I) : fill 1 y = C₁.pt :=
  firstCone.smash_left second (1,y ∘ Sum.inl) (mixed_one ((y ∘ Sum.inl) ∘ Sum.inl)) (Delta.delta (y ∘ Sum.inr))

def folded {N : Type} [DecidableEq N] (i : N) (y : N → I) : N → I :=
  Function.update y i (fold (fold (y i)))

theorem cone_zero (v : V → I) (x : Equator.P.carrier) :
    cone.f ((0,v),x) = j.f (both.f (folded (.inl none) v,x)) := by
  have hl : folded (.inl none) v ∘ Sum.inl = folded none (v ∘ Sum.inl) := by
    funext i
    simp [folded,Function.update_apply]
  have hr : folded (.inl none) v ∘ Sum.inr = v ∘ Sum.inr := by
    funext i
    simp [folded]
  refine Quot.inductionOn x ?_
  rintro ⟨a,b⟩
  change Y.pair A (mixed ((0,v ∘ Sum.inl),a),arm (v ∘ Sum.inr,b)) =
    Y.pair A (inc.f (arm (folded (.inl none) v ∘ Sum.inl,a)),
      arm (folded (.inl none) v ∘ Sum.inr,b))
  rw [hl,hr,mixed_zero]
  rfl

theorem folded_left {L R : Type} [DecidableEq L] [DecidableEq R]
    (i : L) (y : L ⊕ R → I) : folded (.inl i) y ∘ Sum.inl = folded i (y ∘ Sum.inl) := by
  funext k
  simp [folded,Function.update_apply]

theorem folded_right {L R : Type} [DecidableEq L] [DecidableEq R]
    (i : L) (y : L ⊕ R → I) : folded (.inl i) y ∘ Sum.inr = y ∘ Sum.inr := by
  funext k
  simp [folded]

theorem fill_zero (y : K → I) : fill 0 y = j.f (block (folded first y)) := by
  change cone.f ((0,y ∘ Sum.inl),Delta.delta (y ∘ Sum.inr)) =
    j.f (both.f (folded (.inl (.inl none)) y ∘ Sum.inl,
      Delta.delta (folded (.inl (.inl none)) y ∘ Sum.inr)))
  rw [cone_zero, folded_left, folded_right]

end Barratt.Block

end

/-! Exchange of the factors of one suspended copy of δ. -/
noncomputable section
namespace Barratt.Block

open Slot CubeMap
open scoped unitInterval

def swapV : Equiv.Perm V := Equiv.sumComm T T
def swapK : Equiv.Perm K := Equiv.sumCongr swapV (Equiv.refl Delta.D)

theorem exchange (v : V → I) (z : Equator.P.carrier) :
    (A.exchange A).f (both.f (v,z)) =
      both.f (v ∘ swapV,(HP2.exchange HP2).f z) := by
  refine Quot.inductionOn z ?_
  rintro ⟨x,y⟩
  rfl

theorem swap_boundary (v : V → I) (hv : v ∈ Cube.boundary V) :
    v ∘ swapV ∈ Cube.boundary V := by
  obtain ⟨i,hi⟩ := hv
  exact ⟨swapV.symm i, by simpa using hi⟩

private def twisted : Rep K B := GenLoop.symmAt axis (Permute.pre swapK block)

private theorem twisted_apply (y : K → I) :
    twisted y = both.f ((y ∘ Sum.inl) ∘ swapV, Delta.delta (Delta.reverse (y ∘ Sum.inr))) := by
  let z : K → I := fun i => if i = axis then unitInterval.symm (y axis) else y i
  have hv : (z ∘ swapK) ∘ Sum.inl = (y ∘ Sum.inl) ∘ swapV := by
    funext i
    change z (.inl (swapV i)) = y (.inl (swapV i))
    simp [z,axis]
  have hd : (z ∘ swapK) ∘ Sum.inr = Delta.reverse (y ∘ Sum.inr) := by
    funext i
    change z (.inr i) = _
    simp [z,axis,Delta.reverse,Function.update_apply]
  change both.f ((z ∘ swapK) ∘ Sum.inl, Delta.delta ((z ∘ swapK) ∘ Sum.inr)) = _
  rw [hv,hd]

private theorem exchanged_twist : cl (post (A.exchange A) block) = cl twisted := by
  obtain ⟨H,h₀,h₁,hb⟩ := Delta.anti
  let F : C(I × (K → I),B.carrier) :=
    ⟨fun p => both.f ((p.2 ∘ Sum.inl) ∘ swapV,H (p.1,p.2 ∘ Sum.inr)), by fun_prop⟩
  apply Quotient.sound
  change GenLoop.Homotopic (post (A.exchange A) block) twisted
  refine ⟨{ toContinuousMap := F
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro y
    change both.f ((y ∘ Sum.inl) ∘ swapV,H (0,y ∘ Sum.inr)) =
      (A.exchange A).f (both.f (y ∘ Sum.inl,Delta.delta (y ∘ Sum.inr)))
    rw [h₀, exchange]
  · intro y
    change both.f ((y ∘ Sum.inl) ∘ swapV,H (1,y ∘ Sum.inr)) = twisted y
    rw [h₁, twisted_apply]
  · intro s y hy
    refine Eq.trans ?_ ((post (A.exchange A) block).property y hy).symm
    change both.f ((y ∘ Sum.inl) ∘ swapV,H (s,y ∘ Sum.inr)) = _
    rcases Cube.boundary_sum_iff.mp hy with h | h
    · exact boundary _ (swap_boundary _ h) _
    · rw [hb s _ h, both.base]

/-- The extra reflection and the permutation of the suspension coordinates
can change only the sign. This is enough since exactly two copies occur. -/
theorem signed :
    cl (post (A.exchange A) block) = cl block ∨
    cl (post (A.exchange A) block) = (cl block)⁻¹ := by
  have ht : cl twisted = (cl (Permute.pre swapK block))⁻¹ :=
    (HomotopyGroup.inv_spec (i := axis)).symm
  have hs := Permute.sign_rule (fun i j h g => Turn.swap_class i j h g) swapK block
  rw [exchanged_twist,ht,hs]
  split <;> simp

end Barratt.Block

end

/-!
# The comparison map and its Moore extension

Group the four letters in the order (1,3),(2,4). The cubical formula uses
the same two-cone map in both blocks. Only the very first circle variable
is replaced by its Moore cone.
-/
noncomputable section
namespace Barratt.Phi

open CubeMap Block Slot
open scoped unitInterval

abbrev N := K ⊕ K
instance : DecidableEq N := by
  letI : DecidableEq K := inferInstance
  exact inferInstanceAs (DecidableEq (K ⊕ K))
abbrev Four := B.smash B
abbrev Mixed := C₁.smash B
def i : N := .inl first
def attach : Four.Map Mixed := Based.smashRight Block.j B
def outer : Four.Map Four := B.exchange B
def inner : Four.Map Four :=
  Based.thenMap (Based.smashRight (A.exchange A) B) (Based.smashLeft B (A.exchange A))

def phi : Rep N Four := Double.square block

theorem dimension : Fintype.card N = 100 := by simp [N]

/-- (12)(34) exchanges the two copies. -/
theorem fixed_outer : cl (post outer phi) = cl phi :=
  Double.outer block (by rw [Block.dimension]; exact ⟨25,rfl⟩)

/-- (13)(24) acts within both copies. -/
theorem fixed_inner : cl (post inner phi) = cl phi :=
  Double.inner block (post (A.exchange A) block) signed

def face : C(I × (N → I),Mixed.carrier) :=
  ⟨fun p => C₁.pair B (fill p.1 (p.2 ∘ Sum.inl),block (p.2 ∘ Sum.inr)), by fun_prop⟩

theorem face_side (s : I) (y : N → I) (hy : y ∈ Cube.boundary N) :
    face (s,y) = Mixed.pt := by
  change C₁.pair B (fill s (y ∘ Sum.inl),block (y ∘ Sum.inr)) = _
  rcases Cube.boundary_sum_iff.mp hy with h | h
  · rw [GenLoop.boundary (fill s) _ h, Based.pair_left]
  · rw [GenLoop.boundary block _ h, Based.pair_right]

theorem face_end (y : N → I) : face (1,y) = Mixed.pt := by
  change C₁.pair B (fill 1 (y ∘ Sum.inl),block (y ∘ Sum.inr)) = _
  rw [fill_one,Based.pair_left]

theorem face_start (y : N → I) : face (0,y) = repeatDouble i 2 (post attach phi) y := by
  rw [repeatDouble_two]
  change C₁.pair B (fill 0 (y ∘ Sum.inl),block (y ∘ Sum.inr)) =
    C₁.pair B (Block.j.f (block (folded (.inl first) y ∘ Sum.inl)),
      block (folded (.inl first) y ∘ Sum.inr))
  rw [fill_zero, folded_left, folded_right]

def filling : Path (repeatDouble i 2 (post attach phi)) GenLoop.const where
  toFun s := ⟨face.curry s, face_side s⟩
  continuous_toFun := face.curry.continuous.subtype_mk _
  source' := GenLoop.ext _ _ face_start
  target' := GenLoop.ext _ _ face_end

theorem four : cl (post attach phi) ^ 4 = 1 :=
  (cl_repeat i 2 (post attach phi)).symm.trans ((null_iff _).mpr ⟨filling⟩)

/-- A specified extension, retaining its exact cone formula. -/
def extension : Extension i 2 (post attach phi) := by
  let u := descend (post attach phi)
  let F := Sum.elim u.f face
  have hc : Continuous F := u.f.continuous.sumElim face.continuous
  have hr : ∀ a b, CubeMap.Rel i 2 a b → F a = F b := by
    intro a b r
    cases r with
    | attach y =>
      change face (0,y) = u.f (repeatDouble i 2 universal y)
      have h := post_repeat i 2 universal (descend (post attach phi))
      rw [post_universal] at h
      exact (face_start y).trans (congrArg (fun z : Rep N Mixed => z y) h.symm)
    | tip y => exact (face_end y).trans u.base.symm
    | side s y hy => exact (face_side s y hy).trans u.base.symm
  exact ⟨⟨⟨Quot.lift F hr,continuous_quot_lift hr hc⟩,u.base⟩,fun _ => rfl⟩

theorem extension_face (s : I) (y : N → I) :
    extension.map.f (Quot.mk (CubeMap.Rel i 2) (.inr (s,y))) = face (s,y) := rfl

end Barratt.Phi

end

/-!
# Pinching a slot onto its upper cell

For the Hopf factor we collapse the embedded quaternionic line. For the
Moore factor the first cone parameter becomes a meridian of the suspended
circle. Both formulas hold on the actual cubical representatives.
-/

noncomputable section
namespace Barratt.UpperSlot

open scoped unitInterval OnePoint

def U := HP2.collapse (Set.range HopfCone.lower)

def p : HP2.Map U := ⟨⟨Quot.mk _, continuous_quot_mk⟩, rfl⟩

theorem p_lower (z : HopfCone.S4) : p.f (HopfCone.lower z) = U.pt :=
  Quot.sound ⟨⟨z,rfl⟩,⟨∞,HopfCone.lower_base⟩⟩

theorem p_surjective : Function.Surjective p.f := by
  intro y
  refine Quot.inductionOn y ?_
  exact fun x => ⟨x,rfl⟩

def V := (S1.smash U).susp 18

def project : Slot.A.Map V := Based.suspMap (Based.smashLeft S1 p) 18

def arm : C((Slot.T → I) × U.carrier,V.carrier) :=
  ⟨fun z => Slot.suspended (S1.smash U) 18
    (Slot.rest z.1, S1.pair U (Slot.circle (z.1 none),z.2)),
    by unfold Slot.rest; fun_prop⟩

theorem natural (v : Slot.T → I) (x : HP2.carrier) :
    project.f (Slot.arm (v,x)) = arm (v,p.f x) :=
  Slot.suspended_natural (Based.smashLeft S1 p) 18 (Slot.rest v)
    (S1.pair HP2 (Slot.circle (v none),x))

theorem arm_base (v : Slot.T → I) : arm (v,U.pt) = V.pt := by
  rw [← p.base, ← natural, Slot.arm_base, project.base]

theorem arm_boundary (v : Slot.T → I) (hv : v ∈ Cube.boundary Slot.T) (x : U.carrier) :
    arm (v,x) = V.pt := by
  obtain ⟨y,rfl⟩ := p_surjective x
  rw [← natural, Slot.arm_boundary v hv, project.base]

theorem q_mixed (s : I) (v : Slot.T → I) (x : HP2.carrier) :
    q.f (Slot.mixed ((s,v),x)) = Slot.suspended (S1.sus.smash HP2) 18
      (Slot.rest v, S1.sus.pair HP2 (S1.meridian (s,Slot.circle (v none)),x)) :=
  Slot.suspended_natural (Based.smashRight pinchMoore HP2) 18 (Slot.rest v)
    (Moore2.pair HP2 (Slot.coneCircle (s,v none),x))

theorem q_mixed_zero (v : Slot.T → I) (x : HP2.carrier) :
    q.f (Slot.mixed ((0,v),x)) = TopA.pt := by
  rw [q_mixed, S1.meridian_base 0 _ (.inl rfl), Based.pair_left, Slot.suspended_base]
  rfl

end Barratt.UpperSlot

end
