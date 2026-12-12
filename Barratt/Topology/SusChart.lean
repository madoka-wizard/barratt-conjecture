import Barratt.Topology.Pinch
import Barratt.Topology.LocalCompact
import Barratt.Geometry.Slot

/-!
# The strict fiber of the pinch map

A point of X maps to the base point of Q precisely when it lies in
the image of the inclusion of ΣA. The argument is by quotient induction.
-/

noncomputable section
namespace Barratt

open scoped unitInterval

namespace Based

private theorem collapse_iff (A : Based) (p : A.carrier → Prop) (hp : p A.pt)
    (x : A.carrier) : Quot.mk _ x = (A.collapse p).pt ↔ p x := by
  let mark : (A.collapse p).carrier → Prop :=
    Quot.lift p (fun _ _ h => propext ⟨fun _ => h.2, fun _ => h.1⟩)
  exact ⟨fun h => (congrArg mark h).mpr hp, fun h => Quot.sound ⟨h,hp⟩⟩

theorem meridian_eq_base_iff (A : Based) (t : I) (a : A.carrier) :
    A.meridian (t,a) = A.sus.pt ↔ t = 0 ∨ t = 1 ∨ a = A.pt :=
  collapse_iff ⟨I × A.carrier, (0,A.pt)⟩
    (fun z => z.1 = 0 ∨ z.1 = 1 ∨ z.2 = A.pt) (Or.inl rfl) (t,a)

theorem smash_eq_base_iff (A D : Based) (a : A.carrier) (d : D.carrier) :
    Quot.mk _ (a,d) = (A.smash D).pt ↔ a = A.pt ∨ d = D.pt :=
  collapse_iff ⟨A.carrier × D.carrier, (A.pt,D.pt)⟩
    (fun z => z.1 = A.pt ∨ z.2 = D.pt) (Or.inl rfl) (a,d)

variable {A B C : Based} (u : A.Map B) (v : B.Map C)
  (he : ∀ b, v.f b = C.pt → ∃ a, u.f a = b)

include he in
theorem smashRight_fiber (D : Based) (x : (B.smash D).carrier)
    (hx : (smashRight v D).f x = (C.smash D).pt) :
    ∃ a, (smashRight u D).f a = x := by
  revert hx
  refine Quot.inductionOn x ?_
  rintro ⟨b,d⟩ hx
  rcases (smash_eq_base_iff C D (v.f b) d).mp hx with hb | hd
  · obtain ⟨a,rfl⟩ := he b hb
    exact ⟨Quot.mk _ (a,d), rfl⟩
  · exact ⟨(A.smash D).pt, (smashRight u D).base.trans
      ((smash_eq_base_iff B D b d).mpr (Or.inr hd)).symm⟩

include he in
theorem suspMap_fiber (n : Nat) (x : (B.susp n).carrier)
    (hx : (suspMap v n).f x = (C.susp n).pt) :
    ∃ a, (suspMap u n).f a = x := by
  induction n with
  | zero => exact he x hx
  | succ n ih =>
    revert hx
    refine Quot.inductionOn x ?_
    rintro ⟨t,b⟩ hx
    rcases ((C.susp n).meridian_eq_base_iff t ((suspMap v n).f b)).mp hx with ht | ht | hb
    · exact ⟨(A.susp (n+1)).pt, (suspMap u (n+1)).base.trans
        ((B.susp n).meridian_base t b (Or.inl ht)).symm⟩
    · exact ⟨(A.susp (n+1)).pt, (suspMap u (n+1)).base.trans
        ((B.susp n).meridian_base t b (Or.inr (Or.inl ht))).symm⟩
    · obtain ⟨a,rfl⟩ := ih b hb
      exact ⟨(A.susp n).meridian (t,a), rfl⟩

end Based

theorem pinchMoore_fiber (x : Moore2.carrier) (hx : pinchMoore.f x = S1.sus.pt) :
    ∃ z, bottom.f z = x := by
  revert hx
  refine Quot.inductionOn x ?_
  rintro (z | ⟨t,z⟩) hx
  · exact ⟨z,rfl⟩
  · rcases (S1.meridian_eq_base_iff t z).mp hx with h | h | h
    · subst t
      exact ⟨z ^ 4, (Quot.sound (.attach z)).symm⟩
    · subst t
      exact ⟨S1.pt, (Quot.sound (.tip z)).symm⟩
    · subst z
      exact ⟨S1.pt, (Quot.sound (.base t)).symm⟩

/-- This is equality of fibers on points. No exactness of homotopy
groups is inferred from this statement. -/
theorem pinch_fiber (x : X.carrier) : pinch.f x = Q.pt ↔ ∃ a, inclusion.f a = x := by
  constructor
  · exact Based.suspMap_fiber (Based.smashRight bottom HP2)
      (Based.smashRight pinchMoore HP2)
      (Based.smashRight_fiber bottom pinchMoore pinchMoore_fiber HP2) 19 x
  · rintro ⟨a,rfl⟩
    exact pinch_inclusion a

end Barratt

end

/-!
# Based charts of cubical spheres

A good chart collapses precisely the boundary and parametrizes every
other point exactly once. It induces a homeomorphism of the reduced
cube with a Hausdorff target. Both smashing charts and reindexing their
coordinates preserve this property.
-/

noncomputable section
namespace Barratt.Chart
open CubeMap
open scoped unitInterval

variable {N M : Type} {D E : Based}

def Good (g : Rep N D) : Prop :=
  Function.Surjective g ∧
  (∀ x, g x = D.pt ↔ x ∈ Cube.boundary N) ∧
  (∀ x y, g x = g y → g x ≠ D.pt → x = y)

theorem bijective [Nonempty N] (g : Rep N D) (hg : Good g) :
    Function.Bijective (descend g).f := by
  constructor
  · intro a b
    refine Quot.inductionOn a (fun x => ?_)
    refine Quot.inductionOn b (fun y => ?_)
    change g x = g y → _
    intro he
    by_cases h : g x = D.pt
    · exact Quot.sound ⟨(hg.2.1 x).mp h, (hg.2.1 y).mp (he.symm.trans h)⟩
    · exact congrArg (Quot.mk _) (hg.2.2 x y he h)
  · intro z
    obtain ⟨x,hx⟩ := hg.1 z
    exact ⟨Quot.mk _ x,hx⟩

def homeo [Nonempty N] [T2Space D.carrier] (g : Rep N D) (hg : Good g) :
    (CubeMap.sphere N).carrier ≃ₜ D.carrier := by
  letI : CompactSpace (CubeMap.sphere N).carrier :=
    Quot.compactSpace (r := fun x y => x ∈ Cube.boundary N ∧ y ∈ Cube.boundary N)
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (descend g).f (bijective g hg)) (descend g).f.continuous

theorem homeo_apply [Nonempty N] [T2Space D.carrier] (g : Rep N D) (hg : Good g)
    (x : N → I) : homeo g hg (Quot.mk _ x) = g x := rfl

def smash (g : Rep N D) (f : Rep M E) : Rep (N ⊕ M) (D.smash E) :=
  ⟨⟨fun y => D.pair E (g (y ∘ Sum.inl), f (y ∘ Sum.inr)), by
    apply (D.pair E).continuous.comp
    exact (g.val.continuous.comp
      (continuous_pi (f := fun y => y ∘ Sum.inl) (fun _ => continuous_apply _))).prodMk
      (f.val.continuous.comp
        (continuous_pi (f := fun y => y ∘ Sum.inr) (fun _ => continuous_apply _)))⟩, by
    intro y hy
    change D.pair E (g (y ∘ Sum.inl), f (y ∘ Sum.inr)) = _
    rcases Cube.boundary_sum_iff.mp hy with hl | hr
    · rw [GenLoop.boundary g _ hl]
      exact D.pair_left _ _
    · rw [GenLoop.boundary f _ hr]
      exact D.pair_right _ _⟩

theorem smash_apply (g : Rep N D) (f : Rep M E) (x : N ⊕ M → I) :
    smash g f x = D.pair E (g (x ∘ Sum.inl), f (x ∘ Sum.inr)) := rfl

/-- In a quotient collapsing a subset to one point, all fibers away
from the collapsed subset are singletons. -/
theorem collapse_inj {E : Type} (P : E → Prop) (x y : E)
    (h : Quot.mk (fun a b => P a ∧ P b) x = Quot.mk _ y) (hx : ¬P x) : x = y := by
  let mark : Quot (fun a b => P a ∧ P b) → Prop :=
    Quot.lift (fun t => x = t) (by
      intro a b hab
      apply propext
      constructor
      · rintro rfl
        exact (hx hab.1).elim
      · rintro rfl
        exact (hx hab.2).elim)
  exact (congrArg mark h).mp rfl

theorem smash_good (g : Rep N D) (f : Rep M E) (hg : Good g) (hf : Good f) :
    Good (smash g f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    refine Quot.inductionOn z ?_
    rintro ⟨a,b⟩
    obtain ⟨x,rfl⟩ := hg.1 a
    obtain ⟨y,rfl⟩ := hf.1 b
    exact ⟨Sum.elim x y, rfl⟩
  · intro x
    exact (D.smash_eq_base_iff E (g (x ∘ Sum.inl)) (f (x ∘ Sum.inr))).trans
      ((or_congr (hg.2.1 _) (hf.2.1 _)).trans Cube.boundary_sum_iff.symm)
  · intro x y he hn
    have hne : ¬(g (x ∘ Sum.inl) = D.pt ∨ f (x ∘ Sum.inr) = E.pt) :=
      fun h => hn ((D.smash_eq_base_iff E _ _).mpr h)
    have hp := collapse_inj (fun p : D.carrier × E.carrier => p.1 = D.pt ∨ p.2 = E.pt)
      (g (x ∘ Sum.inl), f (x ∘ Sum.inr)) (g (y ∘ Sum.inl), f (y ∘ Sum.inr)) he hne
    have hl := hg.2.2 (x ∘ Sum.inl) (y ∘ Sum.inl) (congrArg Prod.fst hp) (not_or.mp hne).1
    have hr := hf.2.2 (x ∘ Sum.inr) (y ∘ Sum.inr) (congrArg Prod.snd hp) (not_or.mp hne).2
    funext i
    cases i with
    | inl i => exact congrFun hl i
    | inr i => exact congrFun hr i

def reindex (e : N ≃ M) (g : Rep N D) : Rep M D := GenLoop.congr D.pt e g

theorem reindex_apply (e : N ≃ M) (g : Rep N D) (x : M → I) :
    reindex e g x = g (x ∘ e) := rfl

theorem reindex_good (e : N ≃ M) (g : Rep N D) (hg : Good g) : Good (reindex e g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    obtain ⟨x,rfl⟩ := hg.1 z
    refine ⟨x ∘ e.symm, ?_⟩
    rw [reindex_apply]
    exact congrArg g (funext fun i => congrArg x (e.symm_apply_apply i))
  · intro x
    constructor
    · intro he
      obtain ⟨i,hi⟩ := (hg.2.1 (x ∘ e)).mp he
      exact ⟨e i,hi⟩
    · exact (reindex e g).property x
  · intro x y he hn
    have hh := hg.2.2 (x ∘ e) (y ∘ e) he hn
    funext j
    simpa using congrFun hh (e.symm j)

end Barratt.Chart

end

/-!
# Cubical charts for reduced suspensions

The meridian parameter can run in either direction. On the complement
of the boundary, equality in the quotient determines both the meridian
parameter and the point of the original chart. Iteration adds one new
coordinate at a time in the order used by `Slot.suspended`.
-/

noncomputable section
namespace Barratt.Chart

open CubeMap
open scoped unitInterval

variable {N : Type} {D : Based}

private theorem single (D : Based) (p q : I × D.carrier)
    (he : D.meridian p = D.meridian q) (hn : D.meridian p ≠ D.sus.pt) : p = q :=
  collapse_inj (fun z : I × D.carrier => z.1 = 0 ∨ z.1 = 1 ∨ z.2 = D.pt) p q he
    (fun h => hn (D.meridian_base _ _ h))

private def Endpoints (f : C(I,I)) : Prop :=
  ∀ t, t = 0 ∨ t = 1 → f t = 0 ∨ f t = 1

private def via (f : C(I,I)) (hf : Endpoints f) (g : Rep N D) : Rep (Option N) D.sus := by
  refine ⟨⟨fun y => D.meridian (f (y none),g (y ∘ some)), by fun_prop⟩, ?_⟩
  rintro y ⟨j,hj⟩
  apply D.meridian_base
  cases j with
  | none => exact (hf _ hj).imp_right Or.inl
  | some i => exact .inr (.inr (GenLoop.boundary g _ ⟨i,hj⟩))

private theorem via_good (f : C(I,I)) (hf : Endpoints f) (hi : Function.Involutive f)
    (g : Rep N D) (hg : Good g) : Good (via f hf g) := by
  refine ⟨?_,?_,?_⟩
  · intro z
    refine Quot.inductionOn z ?_
    rintro ⟨t,a⟩
    obtain ⟨x,rfl⟩ := hg.1 a
    refine ⟨fun j => j.elim (f t) x, ?_⟩
    change D.meridian (f (f t),g x) = D.meridian (t,g x)
    rw [hi]
  · intro y
    refine ⟨?_, GenLoop.boundary _ _⟩
    intro he
    change D.meridian (f (y none),g (y ∘ some)) = D.sus.pt at he
    have endpoint (h : f (y none) = 0 ∨ f (y none) = 1) : y ∈ Cube.boundary (Option N) :=
      ⟨none, by simpa only [hi _] using hf _ h⟩
    rcases (D.meridian_eq_base_iff _ _).mp he with h | h | h
    · exact endpoint (.inl h)
    · exact endpoint (.inr h)
    · obtain ⟨j,hj⟩ := (hg.2.1 _).mp h
      exact ⟨some j,hj⟩
  · intro x y he hn
    have e := single D (f (x none),g (x ∘ some)) (f (y none),g (y ∘ some)) he hn
    have hne : g (x ∘ some) ≠ D.pt :=
      fun h => hn (D.meridian_base _ _ (.inr (.inr h)))
    have et : x none = y none := hi.injective (congrArg Prod.fst e)
    have ex : x ∘ some = y ∘ some := hg.2.2 _ _ (congrArg Prod.snd e) hne
    funext j
    cases j with
    | none => exact et
    | some j => exact congrFun ex j

private def reversed : C(I,I) := ⟨unitInterval.symm, by fun_prop⟩
private theorem reversed_ends : Endpoints reversed := by
  intro t ht
  rcases ht with rfl | rfl <;> simp [reversed]

def meridian (g : Rep N D) : Rep (Option N) D.sus :=
  via (ContinuousMap.id I) (fun _ h => h) g

def reverseMeridian (g : Rep N D) : Rep (Option N) D.sus :=
  via reversed reversed_ends g

theorem meridian_apply (g : Rep N D) (y : Option N → I) :
    meridian g y = D.meridian (y none,g (y ∘ some)) := rfl

theorem reverseMeridian_apply (g : Rep N D) (y : Option N → I) :
    reverseMeridian g y = D.meridian (unitInterval.symm (y none),g (y ∘ some)) := rfl

theorem meridian_good (g : Rep N D) (hg : Good g) : Good (meridian g) :=
  via_good (ContinuousMap.id I) _ (fun _ => rfl) g hg

theorem reverseMeridian_good (g : Rep N D) (hg : Good g) : Good (reverseMeridian g) :=
  via_good reversed reversed_ends unitInterval.symm_involutive g hg

def susp (n : Nat) (g : Rep N D) : Rep (Fin n ⊕ N) (D.susp n) := by
  refine ⟨⟨fun y => Slot.suspended D n (y ∘ Sum.inl,g (y ∘ Sum.inr)), by fun_prop⟩, ?_⟩
  intro y hy
  change Slot.suspended D n (y ∘ Sum.inl,g (y ∘ Sum.inr)) = _
  rcases Cube.boundary_sum_iff.mp hy with h | h
  · exact Slot.suspended_boundary _ _ _ h _
  · rw [GenLoop.boundary g _ h, Slot.suspended_base]

theorem susp_apply (n : Nat) (g : Rep N D) (y : (Fin n ⊕ N) → I) :
    susp n g y = Slot.suspended D n (y ∘ Sum.inl,g (y ∘ Sum.inr)) := rfl

private def addCoord (n : Nat) : Option (Fin n ⊕ N) ≃ Fin (n+1) ⊕ N where
  toFun
    | none => .inl 0
    | some (.inl i) => .inl i.succ
    | some (.inr j) => .inr j
  invFun
    | .inl i => Fin.cases none (fun k => some (.inl k)) i
    | .inr j => some (.inr j)
  left_inv := by rintro (_ | (i | j)) <;> rfl
  right_inv := by
    rintro (i | j)
    · cases i using Fin.cases <;> rfl
    · rfl

theorem susp_good (n : Nat) (g : Rep N D) (hg : Good g) : Good (susp n g) := by
  induction n with
  | zero =>
    have he : susp 0 g = reindex (Equiv.emptySum (Fin 0) N).symm g :=
      GenLoop.ext _ _ fun _ => rfl
    rw [he]
    exact reindex_good _ _ hg
  | succ n ih =>
    have he : susp (n+1) g = reindex (addCoord n) (meridian (susp n g)) :=
      GenLoop.ext _ _ fun _ => rfl
    rw [he]
    exact reindex_good _ _ (meridian_good _ ih)

end Barratt.Chart

end
