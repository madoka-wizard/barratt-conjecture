import Barratt.AS.Quotient
import Barratt.AS.Cup.Props
import Barratt.Topology.SusChart

section

/-! A trace of a cocycle along a family of closed curves. A primitive
on the cylinder has a difference of endpoint values. This difference
detects the original class and is compatible with external products. -/
namespace Barratt.AS
open scoped unitInterval
open Set Topology Filter

variable {X Y Z R : Type} [Ring R]

def cross (u : Co X R) (v : Co Y R) : Co (X × Y) R :=
  cup (pull Prod.fst u) (pull Prod.snd v)

theorem cross_pull {A B : Type} (f : A → X) (g : B → Y) (u : Co X R) (v : Co Y R) :
    pull (Prod.map f g) (cross u v) = cross (pull f u) (pull g v) := by
  unfold cross
  rw [pull_cup,pull_pull,pull_pull,pull_pull,pull_pull]
  rfl

theorem sub_cross (u v : Co X R) (w : Co Y R) :
    cross (u-v) w = cross u w - cross v w :=
  cup_sub (pull Prod.fst u) (pull Prod.fst v) (pull Prod.snd w)

theorem cross_assoc (u : Co X R) (v : Co Y R) (w : Co Z R) :
    pull (fun x : X × Y × Z => ((x.1,x.2.1),x.2.2)) (cross (cross u v) w) =
      cross u (cross v w) := by
  simp only [cross,pull_cup,pull_pull,cup_assoc]
  rfl

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem Closed.cross_closed [Nonempty X] [Nonempty Y]
    {u : Co X R} {v : Co Y R} (hu : Closed u) (hv : Closed v) : Closed (cross u v) :=
  (hu.pull continuous_fst).cup_closed (hv.pull continuous_snd)

theorem Null.cross_left {u : Co X R} (hu : Null u) (v : Co Y R) : Null (cross u v) :=
  (hu.pull continuous_fst).cup_left _

def endDiff (w : Co (I × X) R) : Co X R :=
  pull (Prod.mk 1) w - pull (Prod.mk 0) w

structure Trace (H : C(I × X,Y)) (u : Co X R) (v : Co Y R) where
  ends : ∀ x, H (1,x) = H (0,x)
  primitive : Co (I × X) R
  based : primitive [] = 0
  cob : Null (pull H v - d primitive)
  edge : endDiff primitive = u

namespace Trace
variable {H : C(I × X,Y)} {u : Co X R} {v : Co Y R} (h : Trace H u v)

include h in
theorem reflects [CompactSpace X] (hv : Exact v) : Exact u := by
  obtain ⟨a,ha⟩ := hv
  have hc : Closed (h.primitive - pull H a) := by
    have e := (ha.pull H.continuous).sub h.cob
    change Null (pull H v - pull H (d a) - (pull H v - d h.primitive)) at e
    unfold Closed
    rw [d_sub,d_pull]
    simpa only [sub_sub_sub_cancel_left] using e
  have hdiff := homotopy_sub (ContinuousMap.id (I × X)) hc 0 1
  change Exact (endDiff (h.primitive - pull H a)) at hdiff
  have e : endDiff (h.primitive - pull H a) = endDiff h.primitive := by
    have hh : (fun x => H (1,x)) = fun x => H (0,x) := funext h.ends
    funext l
    simp only [endDiff,Pi.sub_apply,pull_apply,List.map_map]
    change h.primitive (l.map (Prod.mk 1)) - a (l.map (fun x => H (1,x))) -
        (h.primitive (l.map (Prod.mk 0)) - a (l.map (fun x => H (0,x)))) = _
    rw [hh,sub_sub_sub_cancel_right]
  rwa [e,h.edge] at hdiff

def extend (Z : Type) [TopologicalSpace Z] (H : C(I × X,Y)) : C(I × (X × Z),Y × Z) :=
  ⟨fun p => (H (p.1,p.2.1),p.2.2),by fun_prop⟩

def times [Nonempty Z] {w : Co Z R} (hw : Closed w) :
    Trace (extend Z H) (cross u w) (cross v w) := by
  let r : C(I × (X × Z), (I × X) × Z) :=
    ⟨fun p => ((p.1,p.2.1),p.2.2),by fun_prop⟩
  let a := pull r (cross h.primitive w)
  refine { ends := fun x => Prod.ext (h.ends x.1) rfl, primitive := a,
           based := rfl, cob := ?_, edge := ?_ }
  · have hc : Null (cross (pull H v) w - d (cross h.primitive w)) := by
      unfold cross
      rw [d_cup _ _ (show pull (Prod.snd : (I × X) × Z → Z) w [] = 0 from hw.nil),
        show pull (Prod.fst : (I × X) × Z → I × X) h.primitive [] = 0 from h.based,
        scale_zero,sub_zero,d_pull,d_pull,← sub_sub,← cup_sub]
      exact ((h.cob.pull continuous_fst).cup_left _).sub
        ((Null.pull hw continuous_snd).cup_right _)
    have he := hc.pull r.continuous
    unfold a
    rw [d_pull]
    have eq : pull (extend Z H) (cross v w) = pull r (cross (pull H v) w) := by
      simp only [cross,pull_cup,pull_pull]
      rfl
    rw [eq]
    exact he
  · rw [← h.edge]
    unfold endDiff a
    rw [sub_cross]
    simp only [cross,pull_cup,pull_pull]
    rfl

end Trace
end Barratt.AS

end

section

/-! A class that remains nonzero after exterior product with any nonzero
reduced class on a compact factor. We prove this property constructively
for the classes used below, without a general Künneth theorem. -/
namespace Barratt.AS
open scoped unitInterval

variable {X Y R : Type} [Ring R] [TopologicalSpace X] [TopologicalSpace Y]

structure Strong (u : Co X R) : Prop where
  closed : Closed u
  nonzero : ¬ Exact u
  product : ∀ {T : Type} [TopologicalSpace T] [Nonempty T] [CompactSpace T]
    {v : Co T R}, Closed v → ¬ Exact v → ¬ Exact (cross u v)

namespace Strong

variable {u : Co X R} {v : Co Y R}

theorem of_pull {f : X → Y} (h : Strong (pull f v)) (hf : Continuous f) (hv : Closed v) :
    Strong v := by
  refine ⟨hv,fun he => h.nonzero (he.pull hf),?_⟩
  intro T _ _ _ w hw hn he
  have a := he.pull (hf.prodMap (continuous_id (X := T)))
  rw [cross_pull,pull_id] at a
  exact h.product hw hn a

theorem of_null {a : Co X R} (h : Strong u) (ha : Null (a-u)) : Strong a := by
  refine ⟨?_,fun he => h.nonzero (ha.exact.iff_of_sub.mp he),?_⟩
  · have e := ha.d
    rw [d_sub] at e
    unfold Closed
    simpa only [sub_add_cancel] using e.add h.closed
  · intro T _ _ _ w hw hn he
    have e := ha.cross_left w
    rw [sub_cross] at e
    exact h.product hw hn (e.exact.iff_of_sub.mp he)

theorem of_trace [CompactSpace X] {H : C(I × X,Y)} (h : Strong u)
    (t : Trace H u v) (hv : Closed v) : Strong v := by
  refine ⟨hv,fun he => h.nonzero (t.reflects he),?_⟩
  intro T _ _ _ w hw hn he
  exact h.product hw hn ((t.times hw).reflects he)

theorem of_homotopy [CompactSpace X] [Nonempty Y] {f g : C(X,Y)} (hv : Closed v)
    (h : Strong (pull f v)) (e : f.Homotopic g) : Strong (pull g v) := by
  refine ⟨hv.pull g.continuous,fun he => h.nonzero ((hv.homotopy_iff e).mpr he),?_⟩
  intro T _ _ _ w hw hn he
  let f' : C(X × T,Y × T) := ⟨Prod.map f id,f.continuous.prodMap continuous_id⟩
  let g' : C(X × T,Y × T) := ⟨Prod.map g id,g.continuous.prodMap continuous_id⟩
  obtain ⟨H⟩ := e
  have e' : f'.Homotopic g' := by
    refine ⟨{ toFun := fun p => (H (p.1,p.2.1),p.2.2)
              continuous_toFun := by fun_prop
              map_zero_left := fun p => Prod.ext (H.apply_zero _) rfl
              map_one_left := fun p => Prod.ext (H.apply_one _) rfl }⟩
  have hi := (hv.cross_closed hw).homotopy_iff e'
  change Exact (pull (Prod.map f id) (cross v w)) ↔
    Exact (pull (Prod.map g id) (cross v w)) at hi
  rw [cross_pull,cross_pull,pull_id] at hi
  exact h.product hw hn (hi.mpr he)

theorem times [Nonempty X] [Nonempty Y] [CompactSpace Y] (h : Strong u) (k : Strong v) :
    Strong (cross u v) := by
  refine ⟨h.closed.cross_closed k.closed,h.product k.closed k.nonzero,?_⟩
  intro T _ _ _ w hw hn he
  have e := he.pull (show Continuous (fun x : X × Y × T => ((x.1,x.2.1),x.2.2)) by fun_prop)
  rw [cross_assoc] at e
  exact h.product (k.closed.cross_closed hw) (k.product hw hn) e

end Strong
end Barratt.AS

end

/-! Cutoffs of cochains and the connecting cochain on the cylinder. -/
noncomputable section
namespace Barratt.AS
open Filter Set Topology
open scoped unitInterval

variable {X Y R : Type} [AddCommGroup R]

open Classical in
def gate (S : Set X) (u : Co X R) : Co X R :=
  fun l => if ∀ x ∈ l, x ∈ S then u l else 0

variable {u : Co X R} {n : ℕ}

theorem gate_pull (S : Set Y) (f : X → Y) (v : Co Y R) :
    pull f (gate S v) = gate (f ⁻¹' S) (pull f v) := by
  funext l
  have e : (∀ y ∈ l.map f, y ∈ S) ↔ ∀ x ∈ l, x ∈ f ⁻¹' S := by simp
  rw [pull_apply,gate,gate]
  split
  · rw [if_pos (e.mp ‹_›)]; rfl
  · rw [if_neg (mt e.mpr ‹_›)]

theorem gate_len (hu : Len n u) (S : Set X) : Len n (gate S u) := by
  intro l hl
  simp [gate,hu l hl]

theorem gate_nil (S : Set X) (u : Co X R) : gate S u [] = u [] := by simp [gate]

variable [TopologicalSpace X] {x : X} {S : Set X}

theorem gate_inside (hs : S ∈ 𝓝 x) (u : Co X R) : Germ x (gate S u - u) :=
  ⟨S,hs,fun l hl => by rw [Pi.sub_apply,gate,if_pos hl,sub_self]⟩

theorem gate_outside (hs : Sᶜ ∈ 𝓝 x) (hu : u [] = 0) : Germ x (gate S u) := by
  refine ⟨Sᶜ,hs,?_⟩
  rintro (_|⟨y,l⟩) hl
  · rw [gate_nil,hu]
  · have h : y ∉ S := hl y List.mem_cons_self
    simp [gate,h]

theorem Germ.gate (h : Germ x u) (S : Set X) : Germ x (AS.gate S u) := by
  obtain ⟨U,hU,h⟩ := h
  exact ⟨U,hU,fun l hl => by simp [AS.gate,h l hl]⟩

def upper (X : Type) : Set (I × X) := {z | 1/2 < (z.1:ℝ)}

def ramp (u : Co X R) : Co (I × X) R := gate (upper X) (pull Prod.snd u)
def rise (u : Co X R) : Co (I × X) R := d (ramp u)

omit [TopologicalSpace X] in
theorem ramp_nil (u : Co X R) : ramp u [] = u [] := gate_nil _ _
omit [TopologicalSpace X] in
theorem rise_len (h : Len n u) : Len (n+1) (rise u) := (gate_len (h.pull Prod.snd) _).d

omit [TopologicalSpace X] in
theorem ramp_zero (hu : u [] = 0) : pull (Prod.mk 0) (ramp u) = 0 := by
  funext l
  cases l with
  | nil => exact (ramp_nil u).trans hu
  | cons x l => norm_num [ramp,gate,upper]

omit [TopologicalSpace X] in
theorem ramp_one (u : Co X R) : pull (Prod.mk 1) (ramp u) = u := by
  funext l
  norm_num [ramp,gate,upper,List.map_map,Function.comp_def]

theorem rise_end (hu : Closed u) (x : X) (t : I) (ht : t = 0 ∨ t = 1) :
    Germ (t,x) (rise u) := by
  have hn : u [] = 0 := by
    obtain ⟨S,hS,hs⟩ := hu x
    simpa only [d_cons,d_nil,sub_zero] using hs [x] (by simp [mem_of_mem_nhds hS])
  rcases ht with rfl | rfl
  · have h : (upper X)ᶜ ∈ 𝓝 ((0:I),x) := by
      apply mem_of_superset ((isOpen_lt
        (show Continuous (fun p : I × X => (p.1:ℝ)) by fun_prop)
        (continuous_const (y := (1/2:ℝ)))).mem_nhds (by norm_num))
      exact fun p hp => not_lt_of_ge (le_of_lt (show (p.1:ℝ) < 1/2 from hp))
    exact (gate_outside h (u := pull Prod.snd u) hn).d
  · have h : upper X ∈ 𝓝 ((1:I),x) := by
      exact (isOpen_lt continuous_const
        (show Continuous (fun p : I × X => (p.1:ℝ)) by fun_prop)).mem_nhds (by norm_num)
    have e := (gate_inside h (pull Prod.snd u)).d
    rw [d_sub,d_pull] at e
    have e' := e.add (Null.pull hu (continuous_snd (X := I)) (1,x))
    rw [sub_add_cancel] at e'
    exact e'

theorem rise_side (h : Germ x u) (t : I) : Germ (t,x) (rise u) :=
  ((h.pull (f := Prod.snd) (x := (t,x)) continuous_snd.continuousAt).gate _).d

omit [TopologicalSpace X] in
theorem rise_pull (f : X → Y) (v : Co Y R) :
    pull (Prod.map (id : I → I) f) (rise v) = rise (pull f v) := by
  unfold rise ramp
  rw [← d_pull,gate_pull,pull_pull,pull_pull]
  rfl

theorem rise_null (h : Null u) : Null (rise u) :=
  fun p => rise_side (h p.2) p.1

omit [TopologicalSpace X] in
theorem rise_sub (u v : Co X R) : rise (u-v) = rise u - rise v := by
  unfold rise
  rw [← d_sub]
  congr 1
  funext l
  simp only [ramp,gate,pull_apply,Pi.sub_apply]
  split <;> simp

end Barratt.AS

end

/-! Supported cocycles on pointed compacta, with their suspension and
exterior smash product. -/
noncomputable section
namespace Barratt.AS
open scoped unitInterval
open Set Topology Filter

theorem based_nonempty (D : Based) : Nonempty D.carrier := ⟨D.pt⟩
attribute [local instance] based_nonempty

structure Red (D : Based) (R : Type) [Ring R] (n : ℕ) where
  co : Co D.carrier R
  dim : Len (n+1) co
  closed : Closed co
  base : Germ D.pt co

variable {D E : Based} {R : Type} [Ring R] {n m : ℕ}

theorem sus_collapse (D : Based) : Collapse D.meridian D.sus.pt where
  onto z := Quot.inductionOn z fun p => ⟨p,rfl⟩
  off x y h := by
    by_cases e : D.meridian x = D.sus.pt
    · exact .inl e
    · exact .inr (Chart.collapse_inj
        (fun z : I × D.carrier => z.1 = 0 ∨ z.1 = 1 ∨ z.2 = D.pt)
        x y h (fun hz => e (D.meridian_base _ _ hz)))

theorem smash_collapse (D E : Based) : Collapse (D.pair E) (D.smash E).pt where
  onto z := Quot.inductionOn z fun p => ⟨p,rfl⟩
  off x y h := by
    by_cases e : D.pair E x = (D.smash E).pt
    · exact .inl e
    · exact .inr (Chart.collapse_inj
        (fun z : D.carrier × E.carrier => z.1 = D.pt ∨ z.2 = E.pt)
        x y h (fun hz => e ((D.smash_eq_base_iff E _ _).mpr hz)))

namespace Red

def pre (f : D.Map E) (v : Red E R n) : Red D R n where
  co := pull f.f v.co
  dim := v.dim.pull _
  closed := v.closed.pull f.f.continuous
  base := Germ.pull (f := f.f) (by rw [f.base]; exact v.base) f.f.continuous.continuousAt

theorem descent {X : Type} [TopologicalSpace X] [CompactSpace X]
    [CompactSpace E.carrier] [T2Space E.carrier] {q : C(X,E.carrier)}
    (hq : Collapse q E.pt) {u : Co X R} (hl : Len (n+1) u) (hc : Closed u)
    (h : ∀ x, q x = E.pt → Germ x u) :
    ∃ v : Red E R n, Null (pull q v.co - u) := by
  obtain ⟨v,hv,hb,he⟩ := hq.descend_closed hc h
  have hc' : Closed (part (n+1) v) := by
    unfold Closed
    rw [d_part]
    exact Null.part hv _
  have hp : Germ E.pt (part (n+1) v) := by
    obtain ⟨S,hS,hs⟩ := hb
    exact ⟨S,hS,fun l hl => by simp [part,hs l hl]⟩
  refine ⟨⟨part (n+1) v,part_len _ _,hc',hp⟩,?_⟩
  have e : part (n+1) (pull q v) = pull q (part (n+1) v) := by
    funext l
    simp [part]
  have z := he.part (n+1)
  rw [part_sub,e,hl.part] at z
  exact z

variable [CompactSpace D.carrier] [T2Space D.carrier] (u : Red D R n)

theorem has_sus :
    ∃ v : Red D.sus R (n+1), Null (pull D.meridian v.co - rise u.co) := by
  letI := D.sus_compact
  letI := D.sus_t2
  refine descent (sus_collapse D) (rise_len u.dim) (Exact.d _).closed ?_
  rintro ⟨t,x⟩ h
  rcases (D.meridian_eq_base_iff t x).mp h with h | h | h
  · exact rise_end u.closed _ _ (.inl h)
  · exact rise_end u.closed _ _ (.inr h)
  · subst x
    exact rise_side u.base _

def sus : Red D.sus R (n+1) := u.has_sus.choose

theorem sus_pull : Null (pull D.meridian u.sus.co - rise u.co) := u.has_sus.choose_spec

def trace : Trace D.meridian u.co u.sus.co where
  ends x := (D.meridian_base 1 x (.inr (.inl rfl))).trans (D.meridian_base 0 x (.inl rfl)).symm
  primitive := ramp u.co
  based := (ramp_nil _).trans u.base.nil
  cob := u.sus_pull
  edge := by rw [endDiff,ramp_zero u.base.nil,ramp_one,sub_zero]

theorem sus_strong (hu : Strong u.co) : Strong u.sus.co :=
  hu.of_trace u.trace u.sus.closed

variable [CompactSpace E.carrier] [T2Space E.carrier] (v : Red E R m)

theorem has_smash :
    ∃ w : Red (D.smash E) R (n+m), Null (pull (D.pair E) w.co - cross u.co v.co) := by
  letI := D.smash_compact E
  letI := D.smash_t2 E
  refine descent (smash_collapse D E)
    (cup_len_aux n m (u.dim.pull Prod.fst) (v.dim.pull Prod.snd))
    (u.closed.cross_closed v.closed) ?_
  rintro ⟨x,y⟩ h
  rcases (D.smash_eq_base_iff E x y).mp h with rfl | rfl
  · exact (u.base.pull (f := Prod.fst) (x := (D.pt,y)) continuous_fst.continuousAt).cup_left _
  · exact (v.base.pull (f := Prod.snd) (x := (x,E.pt)) continuous_snd.continuousAt).cup_right _

def smash : Red (D.smash E) R (n+m) := (u.has_smash v).choose

theorem smash_pull : Null (pull (D.pair E) (u.smash v).co - cross u.co v.co) :=
  (u.has_smash v).choose_spec

theorem smash_strong (hu : Strong u.co) (hv : Strong v.co) : Strong (u.smash v).co :=
  ((hu.times hv).of_null (u.smash_pull v)).of_pull (D.pair E).continuous (u.smash v).closed

end Red
end Barratt.AS

end

section

/-! Additivity of a supported cocycle on maps with disjoint supports. -/
namespace Barratt.AS
open Filter Set Topology

variable {X Y R : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup R]
  {f g h : X → Y} {x : X} {b : Y} {v : Co Y R}

omit [TopologicalSpace Y] in
theorem Germ.same (e : f =ᶠ[𝓝 x] g) (v : Co Y R) :
    Germ x (AS.pull f v - AS.pull g v) := by
  refine ⟨{z | f z = g z},e,?_⟩
  intro l hl
  have he : l.map f = l.map g := List.map_congr_left hl
  rw [Pi.sub_apply,pull_apply,pull_apply,he,sub_self]

theorem paste [T1Space Y] (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hv : Germ b v) (e : ∀ x, (h x = f x ∧ g x = b) ∨ (h x = g x ∧ f x = b)) :
    Null (pull h v - (pull f v + pull g v)) := by
  intro x
  by_cases ha : f x = b
  · have a : Germ x (pull f v) := Germ.pull (f := f) (by rwa [ha]) hf.continuousAt
    by_cases hc : g x = b
    · have h₀ : h x = b := by rcases e x with r|r <;> simp [r.1,ha,hc]
      have c : Germ x (pull g v) := Germ.pull (f := g) (by rwa [hc]) hg.continuousAt
      have d : Germ x (pull h v) := Germ.pull (f := h) (by rwa [h₀]) hh.continuousAt
      exact d.sub (a.add c)
    · have he : h =ᶠ[𝓝 x] g := by
        filter_upwards [hg.continuousAt.preimage_mem_nhds
          (isOpen_compl_singleton.mem_nhds hc)] with z hz
        exact ((e z).resolve_left (fun h => hz h.2)).1
      rw [add_comm,← sub_sub]
      exact (Germ.same he v).sub a
  · have he : h =ᶠ[𝓝 x] f := by
      filter_upwards [hf.continuousAt.preimage_mem_nhds
        (isOpen_compl_singleton.mem_nhds ha)] with z hz
      exact ((e z).resolve_right (fun h => hz h.2)).1
    have hc : g x = b := ((e x).resolve_right (fun h => ha h.2)).2
    rw [← sub_sub]
    exact (Germ.same he v).sub (Germ.pull (f := g) (by rwa [hc]) hg.continuousAt)

theorem local_one {w : Co X R} (h : Len 1 w) (hc : Germ x (d w)) (hz : w [x] = 0) :
    Germ x w := by
  obtain ⟨S,hS,hs⟩ := hc
  refine ⟨S,hS,?_⟩
  intro l hl
  by_cases he : l.length = 1
  · rcases l with _|⟨y,_|⟨z,l⟩⟩ <;> try simp at he
    have hy := hl y List.mem_cons_self
    have e := hs [x,y] (by simp [hy,mem_of_mem_nhds hS])
    simpa only [d_cons,d_nil,front_apply,hz,sub_zero] using e
  · exact h l he

end Barratt.AS

end
