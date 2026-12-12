import Barratt.AS.Bock.Row

/-! A primitive over a closed compact subspace extends to a local
primitive. A finite closed refinement supplies a vertex map suitable
for the prism, even when there is no continuous retraction. -/
noncomputable section
namespace Barratt.AS
open Filter Set Topology

variable {X Y R : Type} [TopologicalSpace X] [TopologicalSpace Y] [Ring R]
  [CompactSpace X] [Nonempty X] [CompactSpace Y] [T2Space Y]

theorem near_choice (i : C(X,Y)) (U : X → Set Y) (hu : ∀ a, U a ∈ 𝓝 (i a)) :
    ∃ r : Y → X, ∀ x, ∃ a : X, U a ∈ 𝓝 (i x) ∧ ∀ᶠ y in 𝓝 (i x), i (r y) ∈ U a := by
  classical
  choose F hf hc hs using fun a => exists_mem_nhds_isClosed_subset (hu a)
  obtain ⟨s,h⟩ := (isCompact_range i.continuous).elim_finite_subcover
    (fun a => interior (F a)) (fun _ => isOpen_interior) (by
      rintro _ ⟨a,rfl⟩; exact mem_iUnion.mpr ⟨a,mem_interior_iff_mem_nhds.mpr (hf a)⟩)
  let P (y : Y) (x : X) := ∀ a ∈ s, y ∈ F a → i x ∈ F a
  let r (y : Y) := if e : ∃ x, P y x then e.choose else Classical.arbitrary X
  refine ⟨r,fun x => ?_⟩
  obtain ⟨a,ha,hex⟩ := mem_iUnion₂.mp (h (mem_range_self x))
  have hg := mem_interior_iff_mem_nhds.mp hex
  refine ⟨a,mem_of_superset hg (hs a),?_⟩
  have e : ∀ᶠ y in 𝓝 (i x), P y x := by
    apply (eventually_all_finset s).mpr
    intro b _
    by_cases q : i x ∈ F b
    · exact Eventually.of_forall fun _ _ => q
    · filter_upwards [(hc b).isOpen_compl.mem_nhds q] with y hy
      exact fun he => False.elim (hy he)
  filter_upwards [e,hg] with y hy hey
  have ex : ∃ z, P y z := ⟨x,hy⟩
  unfold r
  rw [dif_pos ex]
  exact hs a (ex.choose_spec a ha hey)

theorem local_primitive {i : C(X,Y)} (hi : Function.Injective i) {u : Co Y R}
    (hu : ∀ x, Germ (i x) (d u)) (he : Exact (pull i u)) :
    ∃ w : Co Y R, ∀ x, Germ (i x) (u - d w) := by
  obtain ⟨v,hv⟩ := he
  have ex (a : X) : ∃ U ∈ 𝓝 (i a), Van U (d u) ∧ Van (i ⁻¹' U) (pull i u - d v) := by
    obtain ⟨S,hS,hs⟩ := hu a
    obtain ⟨T,hT,ht⟩ := hv a
    rw [(i.continuous.isClosedEmbedding hi).isInducing.nhds_eq_comap] at hT
    obtain ⟨W,hW,hw⟩ := mem_comap.mp hT
    exact ⟨S ∩ W,inter_mem hS hW,fun l hl => hs l (fun x hx => (hl x hx).1),
      fun l hl => ht l (fun x hx => hw (hl x hx).2)⟩
  choose U hU h using ex
  obtain ⟨r,hr⟩ := near_choice i U hU
  refine ⟨pull r v + prism (i ∘ r) id u,fun x => ?_⟩
  obtain ⟨a,ha,hb⟩ := hr x
  have e : Germ (i x) (pull r (pull i u - d v)) := by
    refine ⟨{y | i (r y) ∈ U a},hb,fun l hl => (h a).2 (l.map r) ?_⟩
    intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact hl y hy
  have g : Germ (i x) (prism (i ∘ r) id (d u)) := by
    exact ⟨{y | i (r y) ∈ U a} ∩ U a, inter_mem hb ha,fun l hl =>
      prism_vanish _ _ _ (h a).1 (fun y hy => (hl y hy).1) (fun y hy => (hl y hy).2)⟩
  rw [pull_sub,pull_pull,← d_pull] at e
  have f := prism_formula (i ∘ r) id u
  rw [pull_id] at f
  rw [d_add,show u - (d (pull r v) + d (prism (i ∘ r) id u)) =
    pull (i ∘ r) u - d (pull r v) + prism (i ∘ r) id (d u) by
      rw [← sub_eq_iff_eq_add'.mpr f.symm]; abel]
  exact e.add g

end Barratt.AS

end

/-! The two exactness assertions for the cohomology of a compact
pair. This form uses actual pointed maps and the quotient fiber. -/
noncomputable section
namespace Barratt.AS
open Function

structure Pair {A B C : Based} (i : A.Map B) (p : B.Map C) : Prop where
  inj : Injective i.f
  proj : Collapse p.f C.pt
  fiber : ∀ b, p.f b = C.pt ↔ ∃ a, i.f a = b

namespace Pair
variable {A B C : Based} {i : A.Map B} {p : B.Map C} (h : Pair i p)
variable [CompactSpace A.carrier] [CompactSpace B.carrier] [T2Space B.carrier]
  [CompactSpace C.carrier] [T2Space C.carrier] {R : Type} [Ring R] {n : ℕ}

attribute [local instance] based_nonempty

include h in
theorem descend (v : Red B R n) (he : Exact (pull i.f v.co)) :
    ∃ z : Red C R n, value (pull p.f z.co) = value v.co := by
  obtain ⟨w,hw⟩ := local_primitive h.inj (fun x => v.closed (i.f x)) he
  let a := v.co - d (part n w)
  have f : ∀ b, p.f b = C.pt → Germ b a := by
    intro b hb
    obtain ⟨x,rfl⟩ := (h.fiber b).mp hb
    have e := (hw x).part (n+1)
    rw [part_sub,v.dim.part,← d_part] at e
    exact e
  obtain ⟨z,hz⟩ := Red.descent h.proj (v.dim.sub (part_len n w).d)
    (v.closed.sub (Exact.d _).closed) f
  refine ⟨z,hz.eq_value.trans ?_⟩
  rw [map_sub,zero_value.mpr (Exact.d _),sub_zero]

include h in
theorem inject (z : Red C R (n+1)) (ha : Vanishes A.carrier R n)
    (he : Exact (pull p.f z.co)) : Exact z.co := by
  obtain ⟨w,hw,hh⟩ := he.primitive (z.dim.pull _)
  have hf (x : A.carrier) : p.f (i.f x) = C.pt := (h.fiber _).mpr ⟨x,rfl⟩
  have hc := face_closed z.base hh i.f hf
  have hg (x : A.carrier) : Germ (i.f x) (d w) := by
    have g : Germ (i.f x) (pull p.f z.co) :=
      Germ.pull (f := p.f) (by rw [hf]; exact z.base) p.f.continuous.continuousAt
    simpa only [sub_sub_cancel] using g.sub (hh (i.f x))
  obtain ⟨a,ga⟩ := local_primitive h.inj hg (ha _ (hw.pull _) hc)
  apply h.proj.exact_of_pull z.base (w := w - d a)
  · rwa [d_sub,d_d,sub_zero]
  · intro b hb
    obtain ⟨x,rfl⟩ := (h.fiber b).mp hb
    exact ga x

end Pair
end Barratt.AS

end

/-! The two projective line and Moore circle pairs, and their
products with a pointed space. -/
noncomputable section
namespace Barratt.AS
open Function Based

theorem plane_pair : Pair CellMap.low UpperSlot.p where
  inj := HopfCone.lower_injective
  proj := by
    refine ⟨UpperSlot.p_surjective,fun x y h => ?_⟩
    by_cases e : x ∈ Set.range HopfCone.lower
    · obtain ⟨z,rfl⟩ := e; exact .inl (UpperSlot.p_lower _)
    · exact .inr (Chart.collapse_inj (Set.range HopfCone.lower) x y h e)
  fiber x := by
    refine ⟨fun h => ?_,by rintro ⟨a,rfl⟩; exact UpperSlot.p_lower a⟩
    by_cases e : x ∈ Set.range HopfCone.lower
    · exact e
    · exact ⟨CellMap.S4.pt,CellMap.low.base.trans
        (Chart.collapse_inj (Set.range HopfCone.lower) x HP2.pt h e).symm⟩

theorem moore_pair : Pair bottom pinchMoore where
  inj := Collar.bottom_embedding.injective
  proj := by
    refine ⟨pinchMoore_surjective,?_⟩
    intro x y
    refine Quot.inductionOn x ?_
    rintro (z|⟨t,z⟩)
    · exact fun _ => .inl (pinchMoore_bottom z)
    refine Quot.inductionOn y ?_
    rintro (w|⟨s,w⟩) e
    · exact .inl (e.trans (pinchMoore_bottom w))
    rcases (sus_collapse S1).off (t,z) (s,w) e with h|h
    · exact .inl h
    · cases h; exact .inr rfl
  fiber x := ⟨pinchMoore_fiber x,by rintro ⟨a,rfl⟩; exact pinchMoore_bottom a⟩

variable {A B C : Based} {i : A.Map B} {p : B.Map C} (D : Based)

theorem smashLeft_inj (hi : Injective i.f) : Injective (smashLeft D i).f := by
  intro x y
  refine Quot.inductionOn x ?_
  rintro ⟨d,a⟩
  refine Quot.inductionOn y ?_
  rintro ⟨e,b⟩ h
  have f (z : D.carrier) (w : A.carrier) (he : D.pair B (z,i.f w) = (D.smash B).pt) :
      D.pair A (z,w) = (D.smash A).pt := by
    exact (D.smash_eq_base_iff A z w).mpr (((D.smash_eq_base_iff B _ _).mp he).imp id
      (fun hw => hi (hw.trans i.base.symm)))
  rcases (smash_collapse D B).off (d,i.f a) (e,i.f b) h with g|g
  · exact (f d a g).trans (f e b (h.symm.trans g)).symm
  · obtain ⟨rfl,hb⟩ := Prod.mk.inj g
    obtain rfl := hi hb
    rfl

theorem smashLeft_onto (hp : Surjective p.f) : Surjective (smashLeft D p).f := by
  intro x
  refine Quot.inductionOn x ?_
  rintro ⟨d,c⟩
  obtain ⟨b,rfl⟩ := hp c
  exact ⟨D.pair B (d,b),rfl⟩

theorem Pair.smash (h : Pair i p) : Pair (smashLeft D i) (smashLeft D p) where
  inj := smashLeft_inj D h.inj
  proj := by
    refine ⟨smashLeft_onto D h.proj.onto,?_⟩
    intro x y
    refine Quot.inductionOn x ?_
    rintro ⟨d,a⟩
    refine Quot.inductionOn y ?_
    rintro ⟨e,b⟩ g
    rcases (smash_collapse D C).off (d,p.f a) (e,p.f b) g with f|f
    · exact .inl f
    obtain ⟨rfl,hb⟩ := Prod.mk.inj f
    rcases h.proj.off a b hb with k|rfl
    · exact .inl ((D.smash_eq_base_iff C _ _).mpr (.inr k))
    · exact .inr rfl
  fiber x := by
    constructor
    · refine Quot.inductionOn x ?_
      rintro ⟨d,b⟩ g
      rcases (D.smash_eq_base_iff C d (p.f b)).mp g with f|f
      · exact ⟨(D.smash A).pt,(smashLeft D i).base.trans
          ((D.smash_eq_base_iff B d b).mpr (.inl f)).symm⟩
      obtain ⟨a,rfl⟩ := (h.fiber b).mp f
      exact ⟨D.pair A (d,a),rfl⟩
    · rintro ⟨a,rfl⟩
      refine Quot.inductionOn a ?_
      rintro ⟨d,z⟩
      exact (D.smash_eq_base_iff C d (p.f (i.f z))).mpr (.inr ((h.fiber _).mpr ⟨z,rfl⟩))

end Barratt.AS

end

/-! Upper bounds for reduced cohomology. An encoding needs only to
distinguish different cohomology classes. The bound is in bits. -/
noncomputable section
namespace Barratt.AS

def Count (D : Based) (n b : ℕ) :=
  ∃ e : Red D F₂ n → Fin (2^b), ∀ u v, e u = e v → value u.co = value v.co

variable {A B C : Based} {n a b : ℕ}

def Red.empty (A : Based) (R : Type) [Ring R] (n : ℕ) : Red A R n :=
  ⟨0,fun _ _ => rfl,Exact.zero.closed,Null.zero _⟩

theorem point_class {R : Type} [Ring R] {u : Co A.carrier R} (hl : Len (n+1) u)
    (hc : Closed u) : ∃ v : Red A R n, value u = value v.co := by
  let v := u - d (front A.pt u)
  have hb : Germ A.pt v := by
    obtain ⟨S,hS,hs⟩ := hc A.pt
    exact ⟨S,hS,fun l h => hs (A.pt::l)
      (List.forall_mem_cons.mpr ⟨mem_of_mem_nhds hS,h⟩)⟩
  refine ⟨⟨v,hl.sub (hl.front A.pt).d,hc.sub (Exact.d _).closed,hb⟩,?_⟩
  change value u = value (u - d _)
  rw [map_sub,zero_value.mpr (Exact.d _),sub_zero]

theorem Count.vanishes (h : Count A n 0) : Vanishes A.carrier F₂ n := by
  obtain ⟨e,he⟩ := h
  haveI : Subsingleton (Fin (2 ^ 0)) := inferInstanceAs (Subsingleton (Fin 1))
  intro u hu hc
  obtain ⟨v,hv⟩ := point_class hu hc
  rw [← zero_value,hv,he v (Red.empty _ _ _) (Subsingleton.elim _ _)]
  exact map_zero _

theorem count_zero (h : Vanishes A.carrier F₂ n) : Count A n 0 := by
  exact ⟨fun _ => 0,fun u v _ => (zero_value.mpr (h _ u.dim u.closed)).trans
    (zero_value.mpr (h _ v.dim v.closed)).symm⟩

theorem Count.homeo (h : Count A n a) (e : B.carrier ≃ₜ A.carrier) : Count B n a := by
  obtain ⟨g,hg⟩ := h
  choose v hv using fun u : Red B F₂ n => point_class (A := A) (u.dim.pull e.symm)
    (u.closed.pull e.symm.continuous)
  refine ⟨fun u => g (v u),fun u w he => ?_⟩
  have hh := congrArg (back (e : C(B.carrier,A.carrier)))
    ((hv u).trans ((hg _ _ he).trans (hv w).symm))
  simpa only [back_value,pull_pull,
    show (e.symm ∘ (e : C(B.carrier,A.carrier))) = id from funext e.symm_apply_apply,pull_id] using hh

variable [CompactSpace A.carrier] [CompactSpace B.carrier] [T2Space B.carrier]
  [CompactSpace C.carrier] [T2Space C.carrier]

theorem Pair.count {i : A.Map B} {p : B.Map C} (h : Pair i p)
    (ha : Count A n a) (hb : Count C n b) : Count B n (a+b) := by
  classical
  obtain ⟨f,hf⟩ := ha
  obtain ⟨g,hg⟩ := hb
  let k := fun u : Red B F₂ n => f (Red.pre i u)
  letI : Nonempty (Red B F₂ n) := ⟨Red.empty _ _ _⟩
  let s := Function.invFun k
  have e (u : Red B F₂ n) : Exact (pull i.f (u.diff (s (k u))).co) :=
    eq_value.mp (hf _ _ (Function.invFun_eq (f := k) ⟨u,rfl⟩).symm)
  choose q hq using fun u => h.descend _ (e u)
  let j : (Fin (2^a) × Fin (2^b)) ≃ Fin (2^(a+b)) :=
    Fintype.equivOfCardEq (by simp [pow_add])
  refine ⟨fun u => j (k u,g (q u)),fun u v he => ?_⟩
  obtain ⟨r,t⟩ := Prod.mk.inj (j.injective he)
  have m := congrArg (back p.f) (hg _ _ t)
  rw [back_value,back_value,hq,hq,Red.diff_co,Red.diff_co,map_sub,map_sub,r] at m
  exact sub_left_inj.mp m

end Barratt.AS

end

/-! A cyclic orbit of three independent classes exhausts a
three-bit bound. An additive functional zero on that orbit vanishes
on every reduced class of the indicated degree. -/
noncomputable section
namespace Barratt.AS

variable {X R : Type} [TopologicalSpace X] [Ring R]

theorem Closed.add {u v : Co X R} (h : Closed u) (k : Closed v) : Closed (u + v) := by
  rw [Closed,d_add]; exact Null.add h k

variable {D : Based} {n : ℕ}

def Red.plus (u v : Red D R n) : Red D R n :=
  ⟨u.co+v.co,u.dim.add v.dim,u.closed.add v.closed,u.base.add v.base⟩

theorem Red.plus_co (u v : Red D R n) : (u.plus v).co = u.co + v.co := rfl

namespace Axes
abbrev Bits := Bool × Bool × Bool

variable {V W : Type} [AddCommGroup V] [AddCommGroup W]

def term (a : Bool) (x : V) := if a then x else 0
def form (x y z : V) (b : Bits) := term b.1 x + (term b.2.1 y + term b.2.2 z)

theorem term_inj {a b : Bool} {z : V} (h : z ≠ 0) (e : term a z = term b z) : a = b := by
  cases a <;> cases b <;> simp_all [term]

theorem map_form (q : V →+ W) (x y z : V) (b : Bits) :
    q (form x y z b) = form (q x) (q y) (q z) b := by
  simp only [form,term,map_add,apply_ite q,map_zero]

theorem independent (f : V →+ V) (g : V →+ W) {x y z : V}
    (fx : f x = y) (fy : f y = z) (fz : f z = x)
    (gx : g x = 0) (gy : g y = 0) (gz : g z ≠ 0) : Function.Injective (form x y z) := by
  intro a b h
  have e := congrArg f h
  rw [map_form,map_form,fx,fy,fz] at e
  have d := congrArg f e
  rw [map_form,map_form,fx,fy,fz] at d
  replace h := congrArg g h
  replace e := congrArg g e
  replace d := congrArg g d
  simp only [map_form,gx,gy] at h e d
  simp only [form,show ∀ t : Bool, term t (0:W) = 0 by simp [term],
    zero_add,add_zero] at h e d
  exact Prod.ext (term_inj gz d) (Prod.ext (term_inj gz e) (term_inj gz h))

def select (u : Red D R n) (b : Bool) := if b then u else Red.empty D R n

theorem read_select (u : Red D R n) (b : Bool) : value (select u b).co = term b (value u.co) := by
  cases b
  · exact map_zero _
  · rfl

theorem span (hc : Count D n 3) (a b c : Red D F₂ n)
    (hi : Function.Injective (form (value a.co) (value b.co) (value c.co)))
    (u : Red D F₂ n) : ∃ t, value u.co = form (value a.co) (value b.co) (value c.co) t := by
  obtain ⟨e,he⟩ := hc
  let l := fun t : Bits => (select a t.1).plus ((select b t.2.1).plus (select c t.2.2))
  have hl (t : Bits) : value (l t).co = form (value a.co) (value b.co) (value c.co) t := by
    simp only [l,Red.plus_co,map_add,read_select,form]
  have h : Function.Injective (e ∘ l) := by
    intro x y g
    apply hi; rw [← hl,← hl]
    exact he _ _ g
  have k := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨h,by simp [Bits]⟩
  obtain ⟨t,ht⟩ := k.2 (e u)
  exact ⟨t,(he _ _ ht.symm).trans (hl t)⟩

theorem vanish (hc : Count D n 3) (a b c : Red D F₂ n)
    (hi : Function.Injective (form (value a.co) (value b.co) (value c.co)))
    (q : Value D.carrier F₂ →+ W)
    (ha : q (value a.co) = 0) (hb : q (value b.co) = 0) (hc' : q (value c.co) = 0)
    (u : Red D F₂ n) : q (value u.co) = 0 := by
  obtain ⟨t,ht⟩ := span hc a b c hi u
  rw [ht,map_form,ha,hb,hc']
  simp [form,term]

end Axes
end Barratt.AS

end
