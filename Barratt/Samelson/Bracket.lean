import Barratt.Samelson.Cohen
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.Topology.Algebra.Group.CompactOpen
import Barratt.Samelson.Overlap
import Barratt.Topology.LocalCompact
import Mathlib.Topology.Algebra.Group.Basic
import Barratt.Geometry.Phi

/-! Free homotopy classes with values in a topological group. -/
noncomputable section
namespace Barratt.MapGroup

variable {T G : Type} [TopologicalSpace T] [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

def rel (T G : Type) [TopologicalSpace T] [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] : Con C(T,G) where
  r := ContinuousMap.Homotopic
  iseqv := ContinuousMap.Homotopic.equivalence
  mul' := by
    intro a b c d h k
    exact (ContinuousMap.Homotopic.refl
        (⟨fun p : G × G => p.1 * p.2, by fun_prop⟩ : C(G × G,G))).comp
      (ContinuousMap.Homotopic.prodMk h k)

def cls : C(T,G) →* (rel T G).Quotient := (rel T G).mk'

theorem eq (u v : C(T,G)) : cls u = cls v ↔ u.Homotopic v := (rel T G).eq

theorem commute (u v : C(T,G)) (h : ContinuousMap.Homotopic (u*v) (v*u)) :
    Commute (cls u) (cls v) := (eq _ _).mpr h

theorem leibniz (a b c d : C(T,G)) (h : Cohen.Relations (cls a) (cls b) (cls c) (cls d)) :
    (Cohen.L b a d c).Homotopic (Cohen.L a b d c)⁻¹ ∧
    (Cohen.M a b c d).Homotopic (Cohen.L a b c d * (Cohen.L a b d c)⁻¹) :=
  ⟨(eq _ _).mp h.antiL,(eq _ _).mp h.jacobi⟩

end Barratt.MapGroup

end

/-! Commutator identities on the ordinary product of four suspensions.
The repeated entries commute up to homotopy by separating the two
copies of their common suspension variable. -/
noncomputable section
namespace Barratt.CohenMaps

open MapGroup Cohen Overlap
open scoped commutatorElement

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Based} (u : C(A.sus.carrier,G))

abbrev T (A : Based) := Overlap.Four A.sus.carrier

def a : C(T A,G) := ⟨fun p => u p.1, by fun_prop⟩
def b : C(T A,G) := ⟨fun p => u p.2.1, by fun_prop⟩
def c : C(T A,G) := ⟨fun p => u p.2.2.1, by fun_prop⟩
def d : C(T A,G) := ⟨fun p => u p.2.2.2, by fun_prop⟩

private theorem overlap (f g : C(T A,G)) (i : Fin 4)
    (h : ∀ p : T A, Overlap.coord i p = A.sus.pt → f p = 1 ∧ g p = 1) :
    Commute (cls f) (cls g) :=
  MapGroup.commute f g (commute_prod (A := A) f g i
    (fun p hp => (h p hp).1) (fun p hp => (h p hp).2))

private theorem bracket_apply {X : Type} [TopologicalSpace X] (f g : C(X,G)) (x : X) :
    ⁅f,g⁆ x = ⁅f x,g x⁆ := rfl

theorem relations (h : u A.sus.pt = 1) :
    Relations (cls (a u)) (cls (b u)) (cls (c u)) (cls (d u)) := by
  let ab := ⁅a u,b u⁆
  let cd := ⁅c u,d u⁆
  let abc := ⁅ab,c u⁆
  let abd := ⁅ab,d u⁆
  let abcd := ⁅abc,d u⁆
  let abdc := ⁅abd,c u⁆
  have ha (p : T A) (hp : Overlap.coord 0 p = A.sus.pt) : a u p = 1 :=
    (congrArg u hp).trans h
  have hc (p : T A) (hp : Overlap.coord 2 p = A.sus.pt) : c u p = 1 :=
    (congrArg u hp).trans h
  have hd (p : T A) (hp : Overlap.coord 3 p = A.sus.pt) : d u p = 1 :=
    (congrArg u hp).trans h
  refine ⟨overlap ab abd 0 ?_, overlap abd abdc 0 ?_, overlap abc abdc 0 ?_,
    overlap abd abcd 0 ?_, overlap abd abc 0 ?_, overlap cd abcd 2 ?_,
    overlap cd abc 2 ?_, overlap cd abd 3 ?_, overlap abcd abdc 0 ?_⟩
  all_goals
    intro p hp
    first
    | have hx := ha p hp
      simp [abcd, abdc, abc, abd, ab, bracket_apply, hx]
    | have hx := hc p hp
      simp [abcd, abc, ab, cd, bracket_apply, hx]
    | have hx := hd p hp
      simp [abd, ab, cd, bracket_apply, hx]

theorem identities (h : u A.sus.pt = 1) :
    (L (b u) (a u) (d u) (c u)).Homotopic (L (a u) (b u) (d u) (c u))⁻¹ ∧
    (M (a u) (b u) (c u) (d u)).Homotopic
      (L (a u) (b u) (c u) (d u) * (L (a u) (b u) (d u) (c u))⁻¹) :=
  MapGroup.leibniz _ _ _ _ (relations u h)

end Barratt.CohenMaps

end

/-!
# Descent of homotopies to a fourfold smash

We group the inputs as (1,3) and (2,4). The quotient map is one-to-one
away from the fat wedge. For a topological group target a free homotopy
on the product can be normalized to be constant on the fat wedge. Each
step right-divides by the value obtained by setting one input to its
basepoint. This preserves all previously normalized faces and both
endpoints. No commutativity of the target group is required.
-/

noncomputable section
namespace Barratt.Balanced
open scoped unitInterval
open Topology

abbrev point (G : Type) [Group G] [TopologicalSpace G] : Based := ⟨G,1⟩

abbrev Four (A B C D : Based) := (A.smash C).smash (B.smash D)
abbrev Prod4 (A B C D : Based) := A.carrier × B.carrier × C.carrier × D.carrier

def pack (A B C D : Based) : C(Prod4 A B C D, (Four A B C D).carrier) :=
  ⟨fun p => (A.smash C).pair (B.smash D)
    (A.pair C (p.1,p.2.2.1), B.pair D (p.2.1,p.2.2.2)), by fun_prop⟩

variable {A B C D : Based} {G : Type} [Group G] [TopologicalSpace G]

def wedge (p : Prod4 A B C D) : Prop :=
  p.1 = A.pt ∨ p.2.1 = B.pt ∨ p.2.2.1 = C.pt ∨ p.2.2.2 = D.pt

theorem pack_apply (p : Prod4 A B C D) :
    pack A B C D p = (A.smash C).pair (B.smash D)
      (A.pair C (p.1,p.2.2.1), B.pair D (p.2.1,p.2.2.2)) := rfl

theorem pack_base (p : Prod4 A B C D) (h : wedge p) :
    pack A B C D p = (Four A B C D).pt := by
  rw [pack_apply]
  rcases h with ha | hb | hc | hd
  · rw [ha, Based.pair_left, Based.pair_left]
  · rw [hb, Based.pair_left, Based.pair_right]
  · rw [hc, Based.pair_right, Based.pair_left]
  · rw [hd, Based.pair_right, Based.pair_right]

theorem pack_surjective (A B C D : Based) : Function.Surjective (pack A B C D) := by
  intro z
  refine Quot.inductionOn z ?_
  rintro ⟨x,y⟩
  refine Quot.inductionOn x (fun p => ?_)
  refine Quot.inductionOn y (fun q => ?_)
  exact ⟨(p.1,q.1,p.2,q.2),rfl⟩

private theorem pair_eq {x y : A.carrier × B.carrier} (h : A.pair B x = A.pair B y) :
    x = y ∨ ((x.1 = A.pt ∨ x.2 = B.pt) ∧ (y.1 = A.pt ∨ y.2 = B.pt)) := by
  let r := fun a b : A.carrier × B.carrier =>
    (a.1 = A.pt ∨ a.2 = B.pt) ∧ (b.1 = A.pt ∨ b.2 = B.pt)
  change Quot.mk r x = Quot.mk r y at h
  rw [Quot.eq] at h
  induction h with
  | rel _ _ e => exact Or.inr e
  | refl => exact Or.inl rfl
  | symm _ _ _ ih => exact ih.imp Eq.symm And.symm
  | trans _ _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | ⟨hx,hy⟩
    · exact ih₂
    rcases ih₂ with rfl | ⟨_,hz⟩
    · exact Or.inr ⟨hx,hy⟩
    exact Or.inr ⟨hx,hz⟩

private theorem pair_base {a : A.carrier} {b : B.carrier}
    (h : A.pair B (a,b) = (A.smash B).pt) : a = A.pt ∨ b = B.pt := by
  change A.pair B (a,b) = A.pair B (A.pt,B.pt) at h
  rcases pair_eq h with he | he
  · exact Or.inl (congrArg Prod.fst he)
  · exact he.1

private theorem middle_base (p : Prod4 A B C D)
    (h : A.pair C (p.1,p.2.2.1) = (A.smash C).pt ∨
         B.pair D (p.2.1,p.2.2.2) = (B.smash D).pt) : wedge p := by
  unfold wedge
  rcases h with hl | hr
  · rcases pair_base hl with ha | hc
    · exact .inl ha
    · exact .inr (.inr (.inl hc))
  · rcases pair_base hr with hb | hd
    · exact .inr (.inl hb)
    · exact .inr (.inr (.inr hd))

theorem pack_eq {p q : Prod4 A B C D} (h : pack A B C D p = pack A B C D q) :
    p = q ∨ wedge p ∧ wedge q := by
  rw [pack_apply, pack_apply] at h
  rcases pair_eq h with hm | ⟨hl,hr⟩
  · have hl := congrArg Prod.fst hm
    have hr := congrArg Prod.snd hm
    rcases pair_eq hl with he | ⟨h₁,h₂⟩
    · rcases pair_eq hr with hf | ⟨h₁,h₂⟩
      · left
        have h₁ := congrArg Prod.fst he
        have h₂ := congrArg Prod.fst hf
        have h₃ := congrArg Prod.snd he
        have h₄ := congrArg Prod.snd hf
        exact Prod.ext h₁ (Prod.ext h₂ (Prod.ext h₃ h₄))
      · exact Or.inr ⟨middle_base _ (.inr (Quot.sound ⟨h₁,Or.inl rfl⟩)),
          middle_base _ (.inr (Quot.sound ⟨h₂,Or.inl rfl⟩))⟩
    · exact Or.inr ⟨middle_base _ (.inl (Quot.sound ⟨h₁,Or.inl rfl⟩)),
        middle_base _ (.inl (Quot.sound ⟨h₂,Or.inl rfl⟩))⟩
  · exact Or.inr ⟨middle_base p hl, middle_base q hr⟩

private def unpack (q : (Four A B C D).carrier) : Prod4 A B C D :=
  (pack_surjective A B C D q).choose

private theorem pack_unpack (q : (Four A B C D).carrier) :
    pack A B C D (unpack q) = q := (pack_surjective A B C D q).choose_spec

omit [TopologicalSpace G] in
private theorem recover (f : Prod4 A B C D → G) (hb : ∀ p, wedge p → f p = 1)
    (p : Prod4 A B C D) : f (unpack (pack A B C D p)) = f p := by
  rcases pack_eq (pack_unpack (pack A B C D p)) with he | ⟨h₁,h₂⟩
  · rw [he]
  · rw [hb _ h₁, hb _ h₂]

section Compact

variable [CompactSpace A.carrier] [CompactSpace B.carrier]
    [CompactSpace C.carrier] [CompactSpace D.carrier]
    [T2Space A.carrier] [T2Space B.carrier] [T2Space C.carrier] [T2Space D.carrier]

theorem four_t2 : T2Space (Four A B C D).carrier := by
  letI := A.smash_compact C
  letI := B.smash_compact D
  letI := A.smash_t2 C
  letI := B.smash_t2 D
  exact (A.smash C).smash_t2 (B.smash D)

def descend (f : C(Prod4 A B C D,G))
    (hb : ∀ p, p.1 = A.pt ∨ p.2.1 = B.pt ∨ p.2.2.1 = C.pt ∨ p.2.2.2 = D.pt → f p = 1) :
    (Four A B C D).Map (point G) where
  f := ⟨fun x => f (unpack x), by
    letI : T2Space (Four A B C D).carrier := four_t2
    have hq := IsQuotientMap.of_surjective_continuous
      (pack_surjective A B C D) (pack A B C D).continuous
    apply hq.continuous_iff.mpr
    exact f.continuous.congr (fun p => (recover f hb p).symm)⟩
  base := by
    let p : Prod4 A B C D := (A.pt,B.pt,C.pt,D.pt)
    have hw : wedge p := Or.inl rfl
    change f (unpack (Four A B C D).pt) = 1
    rw [← pack_base p hw, recover f hb, hb p hw]

theorem descend_pack (f : C(Prod4 A B C D,G))
    (hb : ∀ p, p.1 = A.pt ∨ p.2.1 = B.pt ∨ p.2.2.1 = C.pt ∨ p.2.2.2 = D.pt → f p = 1)
    (p : Prod4 A B C D) : (descend f hb).f (pack A B C D p) = f p :=
  recover f hb p

end Compact

variable [IsTopologicalGroup G]

private def trim {P : Type} [TopologicalSpace P] (r : C(P,P)) (H : C(I × P,G)) :
    C(I × P,G) := ⟨fun z => H z * (H (z.1,r z.2))⁻¹, by fun_prop⟩

private def cutA : C(Prod4 A B C D, Prod4 A B C D) :=
  ⟨fun p => (A.pt,p.2), by fun_prop⟩
private def cutB : C(Prod4 A B C D, Prod4 A B C D) :=
  ⟨fun p => (p.1,B.pt,p.2.2), by fun_prop⟩
private def cutC : C(Prod4 A B C D, Prod4 A B C D) :=
  ⟨fun p => (p.1,p.2.1,C.pt,p.2.2.2), by fun_prop⟩
private def cutD : C(Prod4 A B C D, Prod4 A B C D) :=
  ⟨fun p => (p.1,p.2.1,p.2.2.1,D.pt), by fun_prop⟩

private def adjusted (H : C(I × Prod4 A B C D,G)) : C(I × Prod4 A B C D,G) :=
  trim cutD (trim cutC (trim cutB (trim cutA H)))

private theorem adjusted_wedge (H : C(I × Prod4 A B C D,G)) (t : I)
    (p : Prod4 A B C D) (hw : wedge p) : adjusted H (t,p) = 1 := by
  obtain ⟨a,b,c,d⟩ := p
  change a = A.pt ∨ b = B.pt ∨ c = C.pt ∨ d = D.pt at hw
  rcases hw with rfl | rfl | rfl | rfl <;>
    simp only [adjusted,trim,cutA,cutB,cutC,cutD,ContinuousMap.coe_mk,mul_inv_cancel]

private theorem trim_at (r : C(Prod4 A B C D, Prod4 A B C D)) (hr : ∀ p, wedge (r p))
    (t : I) (f : (Four A B C D).Map (point G)) (H : C(I × Prod4 A B C D,G))
    (ht : ∀ p, H (t,p) = f.f (pack A B C D p)) :
    ∀ p, trim r H (t,p) = f.f (pack A B C D p) := by
  intro p
  change H (t,p) * (H (t,r p))⁻¹ = _
  have hf : f.f (Four A B C D).pt = (1 : G) := f.base
  rw [ht p, ht (r p), pack_base _ (hr p), hf, inv_one, mul_one]

private theorem adjusted_at (H : C(I × Prod4 A B C D,G)) (t : I)
    (f : (Four A B C D).Map (point G)) (ht : ∀ p, H (t,p) = f.f (pack A B C D p)) :
    ∀ p, adjusted H (t,p) = f.f (pack A B C D p) :=
  trim_at cutD (fun _ => .inr (.inr (.inr rfl))) t f _
    (trim_at cutC (fun _ => .inr (.inr (.inl rfl))) t f _
      (trim_at cutB (fun _ => .inr (.inl rfl)) t f _
        (trim_at cutA (fun _ => .inl rfl) t f H ht)))

variable [CompactSpace A.carrier] [CompactSpace B.carrier]
    [CompactSpace C.carrier] [CompactSpace D.carrier]
    [T2Space A.carrier] [T2Space B.carrier] [T2Space C.carrier] [T2Space D.carrier]

/-- Continuity of the descended family follows by testing on the product.
The arbitrary representatives chosen by `unpack` disappear by `recover`. -/
private theorem adjusted_continuous (H : C(I × Prod4 A B C D,G)) :
    Continuous (fun z : I × (Four A B C D).carrier => adjusted H (z.1, unpack z.2)) := by
  letI : T2Space (Four A B C D).carrier := four_t2
  let q := fun z : I × Prod4 A B C D => (z.1, pack A B C D z.2)
  have hq : IsQuotientMap q := by
    apply IsQuotientMap.of_surjective_continuous _ (by unfold q; fun_prop)
    exact fun z => ⟨(z.1,unpack z.2),Prod.ext rfl (pack_unpack z.2)⟩
  apply hq.continuous_iff.mpr
  apply (adjusted H).continuous.congr
  rintro ⟨t,p⟩
  exact (recover (fun u => adjusted H (t,u)) (adjusted_wedge H t) p).symm

/-- A free homotopy after pullback to the product is enough to give a
based homotopy on the fourfold smash. -/
theorem lift_homotopy (f g : (Four A B C D).Map (point G))
    (h : ContinuousMap.Homotopic (f.f.comp (pack A B C D)) (g.f.comp (pack A B C D))) :
    ContinuousMap.HomotopicRel f.f g.f {(Four A B C D).pt} := by
  obtain ⟨H⟩ := h
  let F : C(I × Prod4 A B C D,G) := H.toContinuousMap
  refine ⟨{ toFun := fun z => adjusted F (z.1, unpack z.2)
            continuous_toFun := adjusted_continuous F
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro x
    exact (adjusted_at F 0 f (fun p => H.apply_zero p) (unpack x)).trans
      (congrArg f.f (pack_unpack x))
  · intro x
    exact (adjusted_at F 1 g (fun p => H.apply_one p) (unpack x)).trans
      (congrArg g.f (pack_unpack x))
  · intro t x hx
    have he : x = (Four A B C D).pt := hx
    subst x
    let p : Prod4 A B C D := (A.pt,B.pt,C.pt,D.pt)
    have hw : wedge p := Or.inl rfl
    change adjusted F (t,unpack (Four A B C D).pt) = f.f (Four A B C D).pt
    rw [f.base, ← pack_base p hw]
    exact (recover (fun u => adjusted F (t,u)) (adjusted_wedge F t) p).trans
      (adjusted_wedge F t p hw)

end Barratt.Balanced

end

/-! Strict commutator maps on the fourfold smash. -/
noncomputable section
namespace Barratt.Samelson

open Slot Balanced
open scoped commutatorElement

abbrev desusp := (S1.smash HP2).susp 17

theorem A_compact : CompactSpace A.carrier := by
  letI : CompactSpace S1.carrier := inferInstanceAs (CompactSpace Circle)
  letI := HP2_compact
  letI := S1.smash_compact HP2
  exact (S1.smash HP2).susp_compact 18

theorem A_t2 : T2Space A.carrier := by
  letI : CompactSpace S1.carrier := inferInstanceAs (CompactSpace Circle)
  letI : T2Space S1.carrier := inferInstanceAs (T2Space Circle)
  letI := HP2_compact
  letI := HP2_t2
  letI := S1.smash_compact HP2
  letI := S1.smash_t2 HP2
  exact (S1.smash HP2).susp_t2 18

attribute [local instance] A_compact A_t2 Y_compact Y_t2

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {D : Based} [CompactSpace D.carrier] [T2Space D.carrier]

abbrev In (D : Based) (G : Type) [Group G] [TopologicalSpace G] := D.Map (point G)
abbrev Domain (D : Based) := Balanced.Four D A A A
abbrev P (D : Based) := Prod4 D A A A

omit [CompactSpace D.carrier] [T2Space D.carrier] [IsTopologicalGroup G] in
theorem at_base (v : In D G) : (v.f D.pt : G) = 1 := v.base

def raw (v : In D G) (u : In A G) : C(P D,G) :=
  ⟨fun p => Cohen.L (v.f p.1 : G) (u.f p.2.1) (u.f p.2.2.1) (u.f p.2.2.2), by
    unfold Cohen.L
    simp only [commutatorElement_def]
    fun_prop⟩

def L (v : In D G) (u : In A G) : In (Domain D) G :=
  Balanced.descend (A := D) (B := A) (C := A) (D := A) (raw v u) (by
    intro p hp
    rcases hp with h | h | h | h <;>
      simp [raw,Cohen.L,h,at_base u,at_base v])

def raw34 (u : In A G) : C(P A,G) :=
  ⟨fun p => Cohen.L (u.f p.1 : G) (u.f p.2.1) (u.f p.2.2.2) (u.f p.2.2.1), by
    unfold Cohen.L
    simp only [commutatorElement_def]
    fun_prop⟩

def L34 (u : In A G) : In Phi.Four G :=
  Balanced.descend (A := A) (B := A) (C := A) (D := A) (raw34 u) (by
    intro p hp
    rcases hp with h | h | h | h <;>
      simp [raw34,Cohen.L,h,at_base u])

def rawM (u : In A G) : C(P A,G) :=
  ⟨fun p => Cohen.M (u.f p.1 : G) (u.f p.2.1) (u.f p.2.2.1) (u.f p.2.2.2), by
    unfold Cohen.M
    simp only [commutatorElement_def]
    fun_prop⟩

def M (u : In A G) : In Phi.Four G :=
  Balanced.descend (A := A) (B := A) (C := A) (D := A) (rawM u) (by
    intro p hp
    rcases hp with h | h | h | h <;>
      simp [rawM,Cohen.M,h,at_base u])

def π₄ (D : Based) := pack D A A A

theorem L_pack (v : In D G) (u : In A G) (p : P D) :
    (L v u).f (π₄ D p) =
      Cohen.L (v.f p.1 : G) (u.f p.2.1) (u.f p.2.2.1) (u.f p.2.2.2) := by
  unfold L π₄
  rw [descend_pack]
  rfl

theorem L34_pack (u : In A G) (p : P A) :
    (L34 u).f (π₄ A p) =
      Cohen.L (u.f p.1 : G) (u.f p.2.1) (u.f p.2.2.2) (u.f p.2.2.1) := by
  unfold L34 π₄
  rw [descend_pack]
  rfl

theorem M_pack (u : In A G) (p : P A) :
    (M u).f (π₄ A p) =
      Cohen.M (u.f p.1 : G) (u.f p.2.1) (u.f p.2.2.1) (u.f p.2.2.2) := by
  unfold M π₄
  rw [descend_pack]
  rfl

theorem outer_pack (p : P A) :
    Phi.outer.f (π₄ A p) = π₄ A (p.2.1,p.1,p.2.2.2,p.2.2.1) := rfl
theorem inner_pack (p : P A) :
    Phi.inner.f (π₄ A p) = π₄ A (p.2.2.1,p.2.2.2,p.1,p.2.1) := rfl
theorem attach_pack (p : P A) :
    Phi.attach.f (π₄ A p) = π₄ Y (inc.f p.1,p.2) := rfl

end Barratt.Samelson

end
