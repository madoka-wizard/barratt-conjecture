import Barratt.AS.Cone.Vanish
import Barratt.AS.Axes

/-! Cohomology above the dimension of a cubically charted sphere.
Together with the mapping cone this also treats HP². -/
noncomputable section
namespace Barratt.AS
open Filter Set Topology

variable {X R : Type} [TopologicalSpace X] [Ring R] {n k : ℕ}

theorem discrete_vanish [DiscreteTopology X] (h : 0 < n) : Vanishes X R n := by
  intro u hu hc
  let v : Co X R := fun l => match l with
    | [] => 0
    | y::_ => u (y::l)
  refine ⟨v,fun x => ⟨{x},isOpen_discrete _ |>.mem_nhds (mem_singleton x),?_⟩⟩
  intro l hl
  have he : d v l = d (front x u) l := by
    apply d_congr
    rintro (_|⟨a,s⟩) hs
    · exact (hu [x] (by simp; omega)).symm
    · have ha : a = x := hl _ (hs _ (by simp))
      subst a; rfl
  obtain ⟨S,hS,hs⟩ := hc x
  rw [Pi.sub_apply,he]
  have hx := mem_of_mem_nhds hS
  exact hs (x::l) (List.forall_mem_cons.mpr ⟨hx,fun y hy => (show y = x from hl _ hy).symm ▸ hx⟩)

attribute [local instance] two_compact two_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2 four_compact four_t2 seven_compact seven_t2

theorem above_susp {D : Based} [CompactSpace D.carrier] [T2Space D.carrier]
    (c : PointCollar D) (h : ∀ i, 0 < i → Vanishes D.carrier R i) (e : k < n) :
    Vanishes (D.susp k).carrier R n := by
  induction k generalizing n with
  | zero => exact h _ e
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n => exact (ih (n := n) (by omega)).sus (c.susp k)

theorem sphere_above {D : Based} [T2Space D.carrier] {N : Type} [Fintype N] [Nonempty N]
    {g : CubeMap.Rep N D} (size : Fintype.card N = k+1) (hg : Chart.Good g) (e : k+1 < n) :
    Vanishes D.carrier R n := by
  letI : DiscreteTopology two.carrier := inferInstanceAs (DiscreteTopology (Fin 2))
  let p : N ≃ Fin k ⊕ Unit := Fintype.equivOfCardEq (by simp [size])
  have ha : ∀ i, 0 < i → Vanishes two.carrier R i := fun _ h => discrete_vanish h
  have hb : Vanishes (two.sus.susp k).carrier R n := by
    clear p size
    induction k generalizing n with
    | zero =>
      cases n with
      | zero => omega
      | succ n => exact (ha n (by omega)).sus two_collar
    | succ k ih =>
      cases n with
      | zero => omega
      | succ n => exact (ih (n := n) (by omega)).sus (two_collar.sus.susp k)
  exact hb.homeo (charts p hg (Chart.susp_good k _ loop2_good))

def hopf_equiv : (Cone.model attaching).carrier ≃ₜ HP2.carrier := by
  let f : Quot (Cone.Rel attaching) → HopfCell.Cone := Quot.map id (by
    intro x y he
    cases he with
    | attach q => exact HopfCell.Rel.attach q
    | tip q r => exact HopfCell.Rel.tip q r)
  let g : HopfCell.Cone → Quot (Cone.Rel attaching) := Quot.map id hopfData.step
  let e : Quot (Cone.Rel attaching) ≃ₜ HopfCell.Cone :=
    { toFun := f, invFun := g
      left_inv := fun z => Quot.inductionOn z fun _ => rfl
      right_inv := fun z => Quot.inductionOn z fun _ => rfl
      continuous_toFun := continuous_quot_map _ continuous_id
      continuous_invFun := continuous_quot_map _ continuous_id }
  exact e.trans HopfCell.homeo

end Barratt.AS

end

/-! The suspension bound and the initial two-point space. -/
noncomputable section
namespace Barratt.AS
open Filter Set Topology
open scoped unitInterval

variable {A : Based} [CompactSpace A.carrier] [T2Space A.carrier] {n a : ℕ}

theorem Count.sus (h : Count A n a) (c : PointCollar A) : Count A.sus (n+1) a := by
  obtain ⟨f,hf⟩ := h
  choose w hw he hz hs using fun u : Red A.sus F₂ (n+1) =>
    cylinder_primitive u.closed u.base u.dim
  choose v hv using fun u => point_class (A := A) ((hw u).pull (endAt A 1))
    (face_closed u.base (he u) (endAt A 1) (fun _ => A.meridian_base _ _ (.inr (.inl rfl))))
  refine ⟨fun u => f (v u),fun u t g => eq_value.mpr ?_⟩
  have ht : Exact (pull (endAt A 1) (w u - w t)) := by
    rw [pull_sub,← eq_value,hv,hv]; exact hf _ _ g
  obtain ⟨z,hz',h₁,h₂⟩ := top_correct (w := w u - w t)
    (by rw [pull_sub,hz,hz,sub_self]) (by rw [pull_sub,hs,hs,sub_self]) ht
  apply sus_primitive c (u.closed.sub t.closed) (u.base.sub t.base) (w := z) _ h₁ h₂
  rw [hz',d_sub,pull_sub,sub_sub_sub_comm]
  exact (he u).sub (he t)

theorem Count.susp (h : Count A n a) (c : PointCollar A) (k : ℕ) :
    Count (A.susp k) (n+k) a := by
  induction k with
  | zero => exact h
  | succ k ih =>
    letI := A.susp_compact k
    letI := A.susp_t2 k
    exact ih.sus (c.susp k)

theorem count_two : Count two 0 1 := by
  refine ⟨fun u => u.co [(1 : Fin 2)],fun u v h => congrArg value (funext fun l => ?_)⟩
  by_cases e : l.length = 1
  case neg => rw [u.dim l e,v.dim l e]
  obtain ⟨x,rfl⟩ : ∃ x : Fin 2, l = [x] := by
    rcases l with _|⟨x,_|⟨y,l⟩⟩ <;> try simp at e
    exact ⟨x,rfl⟩
  have z (w : Red two F₂ 0) : w.co [(0:Fin 2)] = 0 := by
    obtain ⟨S,hS,hs⟩ := w.base
    exact hs [two.pt] (by simp [mem_of_mem_nhds hS])
  rcases show x = 0 ∨ x = 1 from (by omega) with rfl|rfl
  · exact (z u).trans (z v).symm
  · exact h

def Budget (D : Based) (p : ℕ → ℕ) := ∀ n, Count D n (p n)

def delay (k : ℕ) (p : ℕ → ℕ) (n : ℕ) := if k ≤ n then p (n-k) else 0
def pointBits (n : ℕ) := if n = 0 then 1 else 0

theorem two_budget : Budget two pointBits := by
  rintro (_|n)
  · exact count_two
  · haveI : DiscreteTopology two.carrier := inferInstanceAs (DiscreteTopology (Fin 2))
    exact count_zero (discrete_vanish (by omega : 0 < n+1))

theorem Budget.susp {p : ℕ → ℕ} (h : Budget A p) (c : PointCollar A) (k : ℕ) :
    Budget (A.susp k) (delay k p) := by
  intro n
  unfold delay
  split
  · have e := (h (n-k)).susp c k
    rwa [Nat.sub_add_cancel (by assumption)] at e
  · exact count_zero (susp_vanish c _ (by omega))

end Barratt.AS

end

/-! Common quotient presentations for changing parentheses and
moving suspension coordinates through a smash product. -/
noncomputable section
namespace Barratt.AS
open Function Topology
open scoped unitInterval

structure Display (X : Type) [TopologicalSpace X] (A : Based) where
  q : C(X,A.carrier)
  proj : Collapse q A.pt

namespace Display
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A B : Based}

def unit (A : Based) : Display A.carrier A :=
  ⟨ContinuousMap.id _,⟨surjective_id,fun _ _ h => .inr h⟩⟩

def reindex (d : Display X A) (e : Y ≃ₜ X) : Display Y A where
  q := d.q.comp e
  proj := ⟨d.proj.onto.comp e.surjective,
    fun x y h => (d.proj.off (e x) (e y) h).imp id (fun he => e.injective he)⟩

def smash (d : Display X A) (e : Display Y B) : Display (X × Y) (A.smash B) where
  q := (A.pair B).comp (d.q.prodMap e.q)
  proj := by
    refine ⟨?_,?_⟩
    · intro z
      obtain ⟨⟨a,b⟩,rfl⟩ := (smash_collapse A B).onto z
      obtain ⟨x,rfl⟩ := d.proj.onto a
      obtain ⟨y,rfl⟩ := e.proj.onto b
      exact ⟨(x,y),rfl⟩
    · rintro ⟨x,y⟩ ⟨z,w⟩ h
      rcases (smash_collapse A B).off (d.q x,e.q y) (d.q z,e.q w) h with f|f
      · exact .inl f
      obtain ⟨g,k⟩ := Prod.mk.inj f
      rcases d.proj.off x z g with g|rfl
      · exact .inl ((A.smash_eq_base_iff B _ _).mpr (.inl g))
      rcases e.proj.off y w k with k|rfl
      · exact .inl ((A.smash_eq_base_iff B _ _).mpr (.inr k))
      exact .inr rfl

def sus (d : Display X A) : Display (I × X) A.sus where
  q := A.meridian.comp ((ContinuousMap.id _).prodMap d.q)
  proj := by
    refine ⟨?_,?_⟩
    · intro z
      obtain ⟨⟨t,a⟩,rfl⟩ := (sus_collapse A).onto z
      obtain ⟨x,rfl⟩ := d.proj.onto a
      exact ⟨(t,x),rfl⟩
    · rintro ⟨t,x⟩ ⟨s,y⟩ h
      rcases (sus_collapse A).off (t,d.q x) (s,d.q y) h with f|f
      · exact .inl f
      obtain ⟨rfl,g⟩ := Prod.mk.inj f
      rcases d.proj.off x y g with g|rfl
      · exact .inl (A.meridian_base _ _ (.inr (.inr g)))
      exact .inr rfl

variable (d : Display X A) (e : Display X B)
  (h : ∀ x, d.q x = A.pt ↔ e.q x = B.pt)
  [CompactSpace X] [T2Space A.carrier] [T2Space B.carrier]

def change : A.carrier → B.carrier := e.q ∘ surjInv d.proj.onto

omit [CompactSpace X] [T2Space A.carrier] [T2Space B.carrier] in
include h in
theorem change_q (x : X) : d.change e (d.q x) = e.q x := by
  rcases d.proj.off _ _ (surjInv_eq d.proj.onto (d.q x)) with g|g
  · have f := (h x).mp ((surjInv_eq d.proj.onto _).symm.trans g)
    exact ((h _).mp g).trans f.symm
  · exact congrArg e.q g

omit [T2Space B.carrier] in
include h in
theorem continuous_change : Continuous (d.change e) := by
  rw [(d.q.continuous.isClosedMap.isQuotientMap d.q.continuous d.proj.onto).continuous_iff,
    show d.change e ∘ d.q = e.q from funext (d.change_q e h)]
  exact e.q.continuous

def homeo (h : ∀ x, d.q x = A.pt ↔ e.q x = B.pt) : A.carrier ≃ₜ B.carrier where
  toFun := d.change e
  invFun := e.change d
  left_inv a := by
    obtain ⟨x,rfl⟩ := d.proj.onto a
    rw [d.change_q e h,e.change_q d (fun x => (h x).symm)]
  right_inv b := by
    obtain ⟨x,rfl⟩ := e.proj.onto b
    rw [e.change_q d (fun x => (h x).symm),d.change_q e h]
  continuous_toFun := d.continuous_change e h
  continuous_invFun := e.continuous_change d (fun x => (h x).symm)

theorem homeo_q (x : X) : d.homeo e h (d.q x) = e.q x := d.change_q e h x

def map (h : ∀ x, d.q x = A.pt ↔ e.q x = B.pt) : A.Map B :=
  ⟨d.homeo e h,by
    obtain ⟨x,hx⟩ := d.proj.onto A.pt
    change d.homeo e h A.pt = _
    rw [← hx,d.homeo_q]; exact (h x).mp hx⟩

theorem map_q (x : X) : (d.map e h).f (d.q x) = e.q x := d.change_q e h x

end Display
end Barratt.AS

end

/-! Pointed changes of coordinates on smash products. -/
noncomputable section
namespace Barratt.AS
open Function
open scoped unitInterval

structure Arrange (A B : Based) where
  e : A.carrier ≃ₜ B.carrier
  base : e A.pt = B.pt

namespace Arrange
open Display
attribute [local instance] Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2

variable {A B C : Based}

def map (a : Arrange A B) : A.Map B := ⟨a.e,a.base⟩
def refl (A : Based) : Arrange A A := ⟨Homeomorph.refl _,rfl⟩
def symm (a : Arrange A B) : Arrange B A :=
  ⟨a.e.symm,by rw [← a.base,a.e.symm_apply_apply]⟩
def trans (a : Arrange A B) (b : Arrange B C) : Arrange A C :=
  ⟨a.e.trans b.e,(congrArg b.e a.base).trans b.base⟩

theorem reflects (a : Arrange A B) (x : A.carrier) : a.e x = B.pt ↔ x = A.pt :=
  ⟨fun h => a.e.injective (h.trans a.base.symm),by rintro rfl; exact a.base⟩

def same {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space A.carrier] [T2Space B.carrier] (d : Display X A) (f : Display X B)
    (h : ∀ x, d.q x = A.pt ↔ f.q x = B.pt) : Arrange A B :=
  ⟨d.homeo f h,(d.map f h).base⟩

theorem same_apply {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space A.carrier] [T2Space B.carrier] (d : Display X A) (f : Display X B)
    (h : ∀ x, d.q x = A.pt ↔ f.q x = B.pt) (x : X) :
    (same d f h).e (d.q x) = f.q x := d.homeo_q f h x

variable (A B C : Based) [CompactSpace A.carrier] [T2Space A.carrier]
  [CompactSpace B.carrier] [T2Space B.carrier] [CompactSpace C.carrier] [T2Space C.carrier]

def swap : Arrange (A.smash B) (B.smash A) :=
  same ((unit A).smash (unit B)) (((unit B).smash (unit A)).reindex
      (Homeomorph.prodComm _ _)) (by
    rintro ⟨x,y⟩
    exact (A.smash_eq_base_iff B x y).trans
      (or_comm.trans (B.smash_eq_base_iff A y x).symm))

theorem swap_apply (x : A.carrier) (y : B.carrier) :
    (swap A B).e (A.pair B (x,y)) = B.pair A (y,x) := by
  unfold swap
  exact same_apply ((unit A).smash (unit B)) (((unit B).smash (unit A)).reindex
    (Homeomorph.prodComm _ _)) _ (x,y)

def assoc : Arrange (A.smash (B.smash C)) ((A.smash B).smash C) :=
  same ((unit A).smash ((unit B).smash (unit C)))
    ((((unit A).smash (unit B)).smash (unit C)).reindex
      (Homeomorph.prodAssoc _ _ _).symm) (by
    rintro ⟨x,y,z⟩
    change A.pair _ (x,B.pair _ (y,z)) = _ ↔ (A.smash B).pair _ (A.pair _ (x,y),z) = _
    have f (P Q : Based) (p : P.carrier) (q : Q.carrier) :
        P.pair Q (p,q) = (P.smash Q).pt ↔ p = P.pt ∨ q = Q.pt := P.smash_eq_base_iff Q p q
    simp only [f,or_assoc])

theorem assoc_apply (x : A.carrier) (y : B.carrier) (z : C.carrier) :
    (assoc A B C).e (A.pair _ (x,B.pair _ (y,z))) =
      (A.smash B).pair _ (A.pair _ (x,y),z) := by
  unfold assoc
  exact same_apply ((unit A).smash ((unit B).smash (unit C)))
    ((((unit A).smash (unit B)).smash (unit C)).reindex
      (Homeomorph.prodAssoc _ _ _).symm) _ (x,y,z)

def outer : Arrange (A.smash B).sus (A.sus.smash B) :=
  same ((unit A).smash (unit B)).sus (((unit A).sus.smash (unit B)).reindex
    (Homeomorph.prodAssoc _ _ _).symm) (by
    rintro ⟨t,x,y⟩
    change (A.smash B).meridian (t,A.pair B (x,y)) = _ ↔
      A.sus.pair B (A.meridian (t,x),y) = _
    have f (P Q : Based) (p : P.carrier) (q : Q.carrier) :
        P.pair Q (p,q) = (P.smash Q).pt ↔ p = P.pt ∨ q = Q.pt := P.smash_eq_base_iff Q p q
    simp only [f,Based.meridian_eq_base_iff,or_assoc])

theorem outer_apply (t : I) (x : A.carrier) (y : B.carrier) :
    (outer A B).e ((A.smash B).meridian (t,A.pair B (x,y))) =
      A.sus.pair B (A.meridian (t,x),y) := by
  unfold outer
  exact same_apply ((unit A).smash (unit B)).sus (((unit A).sus.smash (unit B)).reindex
    (Homeomorph.prodAssoc _ _ _).symm) _ (t,x,y)

end Arrange
end Barratt.AS

end
