import Barratt.Projective.HPCompact
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Compact Hausdorff models for the Moore smash and its suspensions

The relation defining a Lean `Quot` need not itself be transitive.
For the Moore space we describe its equivalence closure by the graph
of the attachment, including the collapsed tip and base line.
-/

noncomputable section
namespace Barratt

open Topology Set
open scoped unitInterval

theorem quotient_t2 {D : Type} [TopologicalSpace D] [CompactSpace D] [T2Space D]
    (r : D → D → Prop)
    (hr : IsClosed {p : D × D | Quot.mk r p.1 = Quot.mk r p.2}) :
    T2Space (Quot r) := by
  let q := Quot.mk r
  have hclosed : IsClosedMap q := by
    intro s hs
    apply ((isQuotientMap_iff_isClosed.mp (isQuotientMap_quot_mk (r := r))).2 _).mpr
    have he : q ⁻¹' (q '' s) =
        Prod.snd '' ({p : D × D | q p.1 = q p.2} ∩ Prod.fst ⁻¹' s) := by
      ext y
      constructor
      · rintro ⟨x, hx, hxy⟩
        exact ⟨(x,y), ⟨hxy,hx⟩, rfl⟩
      · rintro ⟨⟨x,z⟩, ⟨hxy,hx⟩, rfl⟩
        exact ⟨x,hx,hxy⟩
    rw [he]
    exact isClosedMap_snd_of_compactSpace _ (hr.inter (hs.preimage continuous_fst))
  have hp : IsProperMap q := by
    refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨continuous_quot_mk, hclosed, ?_⟩
    intro y
    obtain ⟨x,rfl⟩ := Quot.exists_rep y
    exact (hr.preimage (show Continuous (fun t : D => (t,x)) by fun_prop)).isCompact
  have hd : (Prod.map q q) '' diagonal D = diagonal (Quot r) := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨⟨a,b⟩,hab,he⟩
      rw [← he]
      exact congrArg q (show a = b from hab)
    · intro h
      change x = y at h
      subst y
      obtain ⟨a,rfl⟩ := Quot.exists_rep x
      exact ⟨(a,a),rfl,rfl⟩
  rw [t2_iff_isClosed_diagonal, ← hd]
  exact (hp.prodMap hp).isClosedMap _ isClosed_diagonal

theorem collapse_t2 {D : Type} [TopologicalSpace D] [CompactSpace D] [T2Space D]
    (p : D → Prop) (h : IsClosed {x | p x}) :
    T2Space (Quot (fun x y => p x ∧ p y)) := by
  let r := fun x y => p x ∧ p y
  have iff' (x y : D) : Quot.mk r x = Quot.mk r y ↔ x = y ∨ p x ∧ p y := by
    constructor
    · intro e
      rw [Quot.eq] at e
      induction e with
      | rel _ _ h => exact Or.inr h
      | refl => exact Or.inl rfl
      | symm _ _ _ ih => exact ih.imp Eq.symm And.symm
      | trans _ _ _ _ _ ih₁ ih₂ =>
        rcases ih₁ with rfl | ⟨hx,hy⟩
        · exact ih₂
        rcases ih₂ with rfl | ⟨_,hz⟩
        · exact Or.inr ⟨hx,hy⟩
        exact Or.inr ⟨hx,hz⟩
    · rintro (rfl | h)
      · rfl
      · exact Quot.sound h
  apply quotient_t2 r
  simp_rw [iff']
  exact isClosed_diagonal.union ((h.preimage continuous_fst).inter (h.preimage continuous_snd))

namespace MooreTopology

private abbrev D := Circle ⊕ I × Circle

/-- Graph of identifications to the bottom circle. -/
private def graph : Set (D × Circle) :=
  range (fun z : Circle => (Sum.inl z, z)) ∪
  range (fun z : Circle => (Sum.inr (0,z), z^4)) ∪
  range (fun z : Circle => (Sum.inr (1,z), 1)) ∪
  range (fun s : I => (Sum.inr (s,1), 1))

private theorem closed_graph : IsClosed graph := by
  unfold graph
  apply IsClosed.union
  · apply IsClosed.union
    · apply IsClosed.union
      · exact (isCompact_range (by fun_prop)).isClosed
      · exact (isCompact_range (by fun_prop)).isClosed
    · exact (isCompact_range (by fun_prop)).isClosed
  · exact (isCompact_range (by fun_prop)).isClosed

private theorem graph_sound (p : D × Circle) (h : p ∈ graph) :
    Quot.mk ConeRel p.1 = Quot.mk ConeRel (.inl p.2) := by
  rcases h with ((⟨z,rfl⟩ | ⟨z,rfl⟩) | ⟨z,rfl⟩) | ⟨s,rfl⟩
  · rfl
  · exact Quot.sound (.attach z)
  · exact Quot.sound (.tip z)
  · exact Quot.sound (.base s)

/-- Used only on the attachment graph, no continuity is asserted. -/
private def value : D → Circle
  | .inl z => z
  | .inr (s,z) => if s = 0 then z^4 else 1

private theorem graph_value (p : D × Circle) (h : p ∈ graph) :
    value p.1 = p.2 := by
  rcases h with ((⟨z,rfl⟩ | ⟨z,rfl⟩) | ⟨z,rfl⟩) | ⟨s,rfl⟩ <;> simp [value]

private theorem relation (x y : D) :
    Quot.mk ConeRel x = Quot.mk ConeRel y ↔
      x = y ∨ ∃ z, (x,z) ∈ graph ∧ (y,z) ∈ graph := by
  constructor
  · intro h
    rw [Quot.eq] at h
    induction h with
    | rel _ _ h =>
      right
      cases h with
      | attach z =>
        exact ⟨z^4, Or.inl (.inl (.inr ⟨z,rfl⟩)), Or.inl (.inl (.inl ⟨_,rfl⟩))⟩
      | tip z =>
        exact ⟨1, Or.inl (.inr ⟨z,rfl⟩), Or.inl (.inl (.inl ⟨_,rfl⟩))⟩
      | base s =>
        exact ⟨1, Or.inr ⟨s,rfl⟩, Or.inl (.inl (.inl ⟨_,rfl⟩))⟩
    | refl => exact Or.inl rfl
    | symm _ _ _ ih =>
      rcases ih with h | ⟨z,hx,hy⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨z,hy,hx⟩
    | trans a b c _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | ⟨z,ha,hb⟩
      · exact ih₂
      rcases ih₂ with rfl | ⟨w,hb',hc⟩
      · exact Or.inr ⟨z,ha,hb⟩
      have he : z = w := (graph_value _ hb).symm.trans (graph_value _ hb')
      subst w
      exact Or.inr ⟨z,ha,hc⟩
  · rintro (rfl | ⟨z,hx,hy⟩)
    · rfl
    · exact (graph_sound _ hx).trans (graph_sound _ hy).symm

private theorem closed_relation :
    IsClosed {p : D × D | Quot.mk ConeRel p.1 = Quot.mk ConeRel p.2} := by
  simp_rw [relation]
  apply isClosed_diagonal.union
  let E : Set ((D × D) × Circle) :=
    {q | (q.1.1,q.2) ∈ graph ∧ (q.1.2,q.2) ∈ graph}
  have he : IsClosed E :=
    (closed_graph.preimage (show Continuous (fun q : (D × D) × Circle =>
      (q.1.1,q.2)) by fun_prop)).inter
      (closed_graph.preimage (show Continuous (fun q : (D × D) × Circle =>
        (q.1.2,q.2)) by fun_prop))
  have hm : {p : D × D | ∃ z, (p.1,z) ∈ graph ∧ (p.2,z) ∈ graph} =
      Prod.fst '' E := by
    ext p
    constructor
    · rintro ⟨z,hx,hy⟩
      exact ⟨(p,z),⟨hx,hy⟩,rfl⟩
    · rintro ⟨⟨q,z⟩,hz,rfl⟩
      exact ⟨z,hz⟩
  change IsClosed {p : D × D | ∃ z, (p.1,z) ∈ graph ∧ (p.2,z) ∈ graph}
  rw [hm]
  exact isClosedMap_fst_of_compactSpace _ he

end MooreTopology

theorem Moore2_compact : CompactSpace Moore2.carrier := Quot.compactSpace
theorem Moore2_t2 : T2Space Moore2.carrier := quotient_t2 ConeRel MooreTopology.closed_relation

namespace Based

theorem smash_compact (A B : Based) [CompactSpace A.carrier] [CompactSpace B.carrier] :
    CompactSpace (A.smash B).carrier := by
  let r := fun x y : A.carrier × B.carrier =>
    (x.1 = A.pt ∨ x.2 = B.pt) ∧ (y.1 = A.pt ∨ y.2 = B.pt)
  exact Quot.compactSpace (r := r)

theorem smash_t2 (A B : Based) [CompactSpace A.carrier] [CompactSpace B.carrier]
    [T2Space A.carrier] [T2Space B.carrier] : T2Space (A.smash B).carrier := by
  apply collapse_t2 (fun z : A.carrier × B.carrier => z.1 = A.pt ∨ z.2 = B.pt)
  exact (isClosed_eq continuous_fst continuous_const).union
    (isClosed_eq continuous_snd continuous_const)

theorem sus_compact (A : Based) [CompactSpace A.carrier] : CompactSpace A.sus.carrier := by
  let p := fun z : I × A.carrier => z.1 = 0 ∨ z.1 = 1 ∨ z.2 = A.pt
  exact Quot.compactSpace (r := fun x y => p x ∧ p y)

theorem sus_t2 (A : Based) [CompactSpace A.carrier] [T2Space A.carrier] :
    T2Space A.sus.carrier := by
  apply collapse_t2 (fun z : I × A.carrier => z.1 = 0 ∨ z.1 = 1 ∨ z.2 = A.pt)
  exact (isClosed_eq continuous_fst continuous_const).union
    ((isClosed_eq continuous_fst continuous_const).union
      (isClosed_eq continuous_snd continuous_const))

theorem susp_compact (A : Based) [CompactSpace A.carrier] (n : Nat) :
    CompactSpace (A.susp n).carrier := by
  induction n with
  | zero => exact ‹CompactSpace A.carrier›
  | succ n ih => exact sus_compact (A.susp n)

theorem susp_t2 (A : Based) [CompactSpace A.carrier] [T2Space A.carrier] (n : Nat) :
    T2Space (A.susp n).carrier := by
  induction n with
  | zero => exact ‹T2Space A.carrier›
  | succ n ih =>
    letI := A.susp_compact n
    exact sus_t2 (A.susp n)

end Based

theorem Y_compact : CompactSpace Y.carrier := by
  letI := Moore2_compact
  letI := HP2_compact
  letI := Moore2.smash_compact HP2
  exact (Moore2.smash HP2).susp_compact 18

theorem Y_t2 : T2Space Y.carrier := by
  letI := Moore2_compact
  letI := HP2_compact
  letI := Moore2_t2
  letI := HP2_t2
  letI := Moore2.smash_compact HP2
  letI := Moore2.smash_t2 HP2
  exact (Moore2.smash HP2).susp_t2 18

theorem Y_locallyCompact : LocallyCompactSpace Y.carrier := by
  letI := Y_compact
  letI := Y_t2
  infer_instance

theorem X_compact : CompactSpace X.carrier := by
  letI := Y_compact
  exact Y.sus_compact

theorem X_t2 : T2Space X.carrier := by
  letI := Y_compact
  letI := Y_t2
  exact Y.sus_t2

end Barratt
