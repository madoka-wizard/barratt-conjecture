import Barratt.AS.Cone.Vanish
import Mathlib.Topology.Maps.Proper.Basic

/-! A family of test maps with extra cubical variables, evaluated on
a Moore domain. All the tests, pastings and homotopies use the same
source, including the same identification at the attaching face. -/
noncomputable section
namespace Barratt.AS

open CubeMap Function
open scoped unitInterval

variable {J N : Type} {P D : Based}

structure Window (J : Type) (P D : Based) where
  eval : C((J → I) × P.carrier,D.carrier)
  side : ∀ t, t ∈ Cube.boundary J → ∀ p, eval (t,p) = D.pt
  point : ∀ t, eval (t,P.pt) = D.pt

namespace Window
variable [Nonempty N] [DecidableEq N] [DecidableEq J] {i : N} {k : ℕ}

abbrev index (J : Type) (i : N) : J ⊕ N := Sum.inr i
abbrev Domain (J : Type) [DecidableEq J] (i : N) (k : ℕ) := Cone.Over (index J i) k

variable (b : Window J (moore i k) D)

def bottom : Rep (J ⊕ N) D where
  val := ⟨fun z => b.eval (z ∘ Sum.inl,(lower i k).f (universal (z ∘ Sum.inr))),by
    have hl : Continuous (fun z : J ⊕ N → I => z ∘ Sum.inl) :=
      continuous_pi fun _ => continuous_apply _
    have hr : Continuous (fun z : J ⊕ N → I => z ∘ Sum.inr) :=
      continuous_pi fun _ => continuous_apply _
    exact b.eval.continuous.comp (hl.prodMk ((lower i k).f.continuous.comp
      (universal.val.continuous.comp hr)))⟩
  property := by
    intro z hz
    rcases Cube.boundary_sum_iff.mp hz with h|h
    · exact b.side _ h _
    · change b.eval (z ∘ Sum.inl,(lower i k).f (universal (z ∘ Sum.inr))) = _
      rw [GenLoop.boundary universal _ h,(lower i k).base,b.point]

theorem repeated (l : ℕ) (z : J ⊕ N → I) :
    repeatDouble (index J i) l b.bottom z =
      b.eval (z ∘ Sum.inl,(lower i k).f (repeatDouble i l universal (z ∘ Sum.inr))) := by
  induction l generalizing z with
  | zero => rfl
  | succ l ih =>
    have hl (s : I) : update z (.inr i) s ∘ Sum.inl = z ∘ Sum.inl := by
      funext j; simp
    have hr (s : I) : update z (.inr i) s ∘ Sum.inr = update (z ∘ Sum.inr) i s := by
      funext j; by_cases e : j = i <;> simp [e]
    simp only [repeatDouble,index,GenLoop.transAt,GenLoop.coe_copy,comp_apply]
    split <;> rw [ih,hl,hr]

def cap : C(I × (J ⊕ N → I),D.carrier) :=
  ⟨fun z => b.eval (z.2 ∘ Sum.inl,Quot.mk (CubeMap.Rel i k) (.inr (z.1,z.2 ∘ Sum.inr))),by
    have hl : Continuous (fun z : I × (J ⊕ N → I) => z.2 ∘ Sum.inl) :=
      continuous_pi fun _ => (continuous_apply _).comp continuous_snd
    have hr : Continuous (fun z : I × (J ⊕ N → I) => z.2 ∘ Sum.inr) :=
      continuous_pi fun _ => (continuous_apply _).comp continuous_snd
    exact b.eval.continuous.comp (hl.prodMk (continuous_quot_mk.comp
      (continuous_inr.comp (continuous_fst.prodMk hr))))⟩

theorem cap_start (z : J ⊕ N → I) :
    b.cap (0,z) = (descend b.bottom).f (repeatDouble (index J i) k universal z) := by
  change _ = post (descend b.bottom) (repeatDouble (index J i) k universal) z
  rw [post_repeat,post_universal,b.repeated]
  exact congrArg (fun w => b.eval (z ∘ Sum.inl,w)) (Quot.sound (.attach _))

omit [DecidableEq J] in
theorem cap_end (z : J ⊕ N → I) : b.cap (1,z) = D.pt :=
  (congrArg (fun w => b.eval (z ∘ Sum.inl,w)) (Quot.sound (.tip _))).trans (b.point _)

omit [DecidableEq J] in
theorem cap_side (s : I) (z : J ⊕ N → I) (hz : z ∈ Cube.boundary (J ⊕ N)) :
    b.cap (s,z) = D.pt := by
  rcases Cube.boundary_sum_iff.mp hz with h|h
  · exact b.side _ h _
  · exact (congrArg (fun w => b.eval (z ∘ Sum.inl,w))
      (Quot.sound (.side s _ h))).trans (b.point _)

def reduced : (moore (index J i) k).Map D where
  f := ⟨Quot.lift (Sum.elim (descend b.bottom).f b.cap) (by
    intro x y he
    cases he with
    | attach z => exact b.cap_start z
    | tip z => exact (b.cap_end z).trans (descend b.bottom).base.symm
    | side s z h => exact (b.cap_side s z h).trans (descend b.bottom).base.symm),
    continuous_quot_lift _ ((descend b.bottom).f.continuous.sumElim b.cap.continuous)⟩
  base := (descend b.bottom).base

def run : (Domain J i k).Map D := Based.thenMap (Cone.squeeze (index J i) k) b.reduced

theorem run_floor (x : (sphere (J ⊕ N)).carrier) :
    b.run.f ((Cone.floor (index J i) k).f x) = (descend b.bottom).f x := rfl

theorem run_panel (s : I) (z : J ⊕ N → I) :
    b.run.f (Cone.top (Cone.Rel (degreeMap (index J i) k)) (s,universal z)) =
      b.eval (z ∘ Sum.inl,Quot.mk (CubeMap.Rel i k) (.inr (s,z ∘ Sum.inr))) := rfl

theorem force [Fintype N] [Fintype J] {m n : ℕ} [NeZero m]
    {u : Red D (ZMod m) (n+1)} {v : Co D.carrier (ZMod m)} (h : Bock D u.co v)
    (r : ℕ) (size : Fintype.card (J ⊕ N) = n+1)
    (mult : 2^k = 4*r) (hd : m ∣ 4)
    (hv : Exact (pull b.run.f v)) : Exact (r • onCube u b.bottom) := by
  have e := Bock.force (u := Red.pre b.run u) (h.pull b.run)
    (Cone.floor (index J i) k) (index J i) k r size mult hd _
    (Cone.contract _) hv
  change Exact (r • pull (Cone.floor (index J i) k).f (pull b.run.f u.co)) at e
  rw [pull_pull] at e
  exact e

end Window
end Barratt.AS

end

/-! Simultaneous evaluation of continuous families of cubical maps,
with a common choice of coordinates at every point. -/
noncomputable section
namespace Barratt.AS
open CubeMap Topology Function
open scoped unitInterval

variable {J N : Type} {P D E T : Based}

namespace Window

def post (b : Window J P D) (u : D.Map E) : Window J P E where
  eval := u.f.comp b.eval
  side := fun t h p => (congrArg u.f (b.side t h p)).trans u.base
  point := fun t => (congrArg u.f (b.point t)).trans u.base

def slice (b : Window J P D) (p : P.carrier) : Rep J D :=
  ⟨⟨fun t => b.eval (t,p),b.eval.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    fun t h => b.side t h p⟩

variable [Nonempty J] [Finite J]
attribute [local instance] cube_t2

def rolled (b : Window J P D) : C((sphere J).carrier × P.carrier,D.carrier) where
  toFun z := (descend (b.slice z.2)).f z.1
  continuous_toFun := by
    have hu := (universal (N := J)).val.continuous.isProperMap.prodMap
      (isProperMap_id (X := P.carrier))
    have hs : Surjective (universal (N := J)).val := by
      intro x; exact Quot.inductionOn x (fun y => ⟨y,rfl⟩)
    have hq := hu.isClosedMap.isQuotientMap hu.continuous
      (hs.prodMap (surjective_id (α := P.carrier)))
    exact hq.continuous_iff.mpr b.eval.continuous

theorem rolled_side (b : Window J P D) (p : P.carrier) :
    b.rolled ((sphere J).pt,p) = D.pt := (descend (b.slice p)).base

theorem rolled_point (b : Window J P D) (x : (sphere J).carrier) :
    b.rolled (x,P.pt) = D.pt := Quot.inductionOn x fun t => b.point t

def pre (b : Window J P D) (g : Rep J (sphere J)) : Window J P D where
  eval := b.rolled.comp ⟨Prod.map g.val id,g.val.continuous.prodMap continuous_id⟩
  side := by
    intro t h p
    change b.rolled (g t,p) = _
    rw [GenLoop.boundary g _ h,b.rolled_side]
  point := fun _ => b.rolled_point _

theorem pre_universal (b : Window J P D) : b.pre universal = b := by
  cases b; rfl

end Window

structure Frame (J : Type) (P T : Based) where
  act : ∀ {D : Based}, Window J P D → T.Map D
  atPoint : ∀ x : T.carrier, ∃ t p, ∀ {D : Based} (w : Window J P D),
    (act w).f x = w.eval (t,p)

namespace Frame

def over (J : Type) [DecidableEq J] [Nonempty N] [DecidableEq N] (i : N) (k : ℕ) :
    Frame J (moore i k) (Window.Domain J i k) where
  act := Window.run
  atPoint := by
    intro x
    refine Quot.inductionOn x ?_
    rintro (y|⟨s,y⟩)
    · refine Quot.inductionOn y ?_
      intro z
      exact ⟨z ∘ Sum.inl,(lower i k).f (universal (z ∘ Sum.inr)),fun _ => rfl⟩
    · refine Quot.inductionOn y ?_
      intro z
      exact ⟨z ∘ Sum.inl,Quot.mk (CubeMap.Rel i k) (.inr (s,z ∘ Sum.inr)),fun _ => rfl⟩

variable (b : Frame J P T)

theorem post (w : Window J P D) (u : D.Map E) :
    ⇑(b.act (w.post u)).f = u.f ∘ (b.act w).f := by
  funext x
  obtain ⟨t,p,h⟩ := b.atPoint x
  rw [h,comp_apply,h]; rfl

theorem homotopy {w z : Window J P D} (h : C(I × ((J → I) × P.carrier),D.carrier))
    (h₀ : ∀ t p, h (0,t,p) = w.eval (t,p)) (h₁ : ∀ t p, h (1,t,p) = z.eval (t,p))
    (hs : ∀ s t, t ∈ Cube.boundary J → ∀ p, h (s,t,p) = D.pt)
    (hp : ∀ s t, h (s,t,P.pt) = D.pt) :
    (b.act w).f.Homotopic (b.act z).f := by
  let V : Based := ⟨C(I,D.carrier),ContinuousMap.const _ D.pt⟩
  let W : Window J P V :=
    ⟨(h.comp ⟨Prod.swap,continuous_swap⟩).curry,
      fun t ht p => ContinuousMap.ext fun s => hs s t ht p,
      fun t => ContinuousMap.ext fun s => hp s t⟩
  let f : C(T.carrier,C(I,D.carrier)) := (b.act W).f
  refine ⟨{ toFun := fun p => f p.2 p.1
            continuous_toFun := by fun_prop
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro x
    obtain ⟨t,p,e⟩ := b.atPoint x
    change (b.act W).f x 0 = _
    rw [e,e]; exact h₀ t p
  · intro x
    obtain ⟨t,p,e⟩ := b.atPoint x
    change (b.act W).f x 1 = _
    rw [e,e]; exact h₁ t p

end Frame
end Barratt.AS

end

/-! Any cubical family on a based space evaluates on its iterated
suspension. This is a second example of the same evaluation interface. -/
noncomputable section
namespace Barratt.AS
open Slot Topology Function
open scoped unitInterval

variable {X : Type} [TopologicalSpace X] {D E : Based}
namespace Collapse
variable {q : C(X,D.carrier)} (hq : Collapse q D.pt)
include hq

def descendMap [CompactSpace X] [T2Space D.carrier] (f : C(X,E.carrier))
    (hf : ∀ x, q x = D.pt → f x = E.pt) : D.Map E := by
  let r := surjInv hq.onto
  have hr (y) : q (r y) = y := surjInv_eq hq.onto _
  have he (x) : f (r (q x)) = f x := by
    rcases hq.off (r (q x)) x (hr _) with h|h
    · exact (hf _ h).trans (hf _ ((hr _).symm.trans h)).symm
    · rw [h]
  exact ⟨⟨f ∘ r,(IsQuotientMap.of_surjective_continuous hq.onto q.continuous).continuous_iff.mpr
    (f.continuous.congr fun x => (he x).symm)⟩,hf _ (hr _)⟩

theorem descendMap_apply [CompactSpace X] [T2Space D.carrier] (f : C(X,E.carrier))
    (hf : ∀ x, q x = D.pt → f x = E.pt) (x : X) :
    (hq.descendMap f hf).f (q x) = f x := by
  change f (surjInv hq.onto (q x)) = _
  have hr := surjInv_eq hq.onto (q x)
  rcases hq.off _ _ hr with h|h
  · exact (hf _ h).trans (hf _ (hr.symm.trans h)).symm
  · rw [h]

end Collapse

theorem susp_zero (D : Based) (n : ℕ) (t : Fin n → I) (x : D.carrier)
    (h : suspended D n (t,x) = (D.susp n).pt) :
    t ∈ Cube.boundary (Fin n) ∨ x = D.pt := by
  induction n with
  | zero => exact .inr h
  | succ n ih =>
    let s (i : Fin n) := t i.succ
    rcases ((D.susp n).meridian_eq_base_iff (t 0) (suspended D n (s,x))).mp h with a|a|a
    · exact .inl ⟨0,.inl a⟩
    · exact .inl ⟨0,.inr a⟩
    · rcases ih s a with ⟨i,hi⟩|he
      · exact .inl ⟨i.succ,hi⟩
      · exact .inr he

theorem susp_collapse (D : Based) (n : ℕ) :
    Collapse (suspended D n) (D.susp n).pt := by
  induction n with
  | zero =>
    exact ⟨fun x => ⟨(Fin.elim0,x),rfl⟩,fun _ _ h => .inr (Prod.ext (Subsingleton.elim _ _) h)⟩
  | succ n ih =>
    refine ⟨?_,?_⟩
    · intro z
      obtain ⟨⟨t,x⟩,rfl⟩ := (sus_collapse (D.susp n)).onto z
      obtain ⟨⟨p,y⟩,rfl⟩ := ih.onto x
      exact ⟨(Fin.cons t p,y),rfl⟩
    · rintro ⟨p,x⟩ ⟨q,y⟩ h
      let f (p : Fin (n+1) → I) (i : Fin n) := p i.succ
      rcases (sus_collapse (D.susp n)).off
        (p 0,suspended D n (f p,x)) (q 0,suspended D n (f q,y)) h with he|he
      · exact .inl he
      have e := Prod.mk.inj he
      rcases ih.off _ _ e.2 with he|he
      · exact .inl ((D.susp n).meridian_base _ _ (.inr (.inr he)))
      refine .inr (Prod.ext ?_ (Prod.mk.inj he).2)
      funext i
      cases i using Fin.cases with
      | zero => exact e.1
      | succ i => exact congrFun (Prod.mk.inj he).1 i

namespace Frame

variable [CompactSpace D.carrier] [T2Space D.carrier]
attribute [local instance] Based.susp_t2

def unroll (n : ℕ) (w : Window (Fin n) D E) : (D.susp n).Map E :=
  (susp_collapse D n).descendMap (E := E) w.eval (by
    rintro ⟨t,x⟩ h
    rcases susp_zero D n t x h with a|a
    · exact w.side _ a _
    · subst x; exact w.point _)

theorem unroll_eval (n : ℕ) (w : Window (Fin n) D E) (t : Fin n → I) (x : D.carrier) :
    (unroll n w).f (suspended D n (t,x)) = w.eval (t,x) :=
  Collapse.descendMap_apply _ _ _ _

def susp (D : Based) [CompactSpace D.carrier] [T2Space D.carrier] (n : ℕ) :
    Frame (Fin n) D (D.susp n) where
  act := unroll n
  atPoint x := by
    obtain ⟨⟨t,y⟩,rfl⟩ := (susp_collapse D n).onto x
    exact ⟨t,y,fun w => unroll_eval _ w _ _⟩

def susWindow (D : Based) (n : ℕ) : Window (Fin n) D (D.susp n) :=
  ⟨suspended D n,suspended_boundary D n,suspended_base D n⟩

theorem unroll_id (n : ℕ) : ⇑((susp D n).act (susWindow D n)).f = id := by
  funext x
  obtain ⟨⟨t,y⟩,rfl⟩ := (susp_collapse D n).onto x
  exact unroll_eval _ _ _ _

end Frame
end Barratt.AS

end
