import Barratt.Cellular.Disk
import Mathlib.Topology.Homotopy.Basic

/-! A disk attached to a closed set. Descend data over the parameter
space using the compact graph of all representatives of a point. -/
noncomputable section
namespace Barratt.Cellular

open scoped unitInterval
open Set Topology Function

structure Cap {E : Type} [TopologicalSpace E] (S : Set E) (L : Type) [Fintype L] where
  chart : C(Disk L,E)
  edge : ∀ v : Disk L, ‖v.val‖ = 1 → chart v ∈ S
  interior : ∀ v : Disk L, ‖v.val‖ < 1 → chart v ∉ S
  inj : ∀ v w : Disk L, ‖v.val‖ < 1 → ‖w.val‖ < 1 → chart v = chart w → v = w

namespace Cap
variable {E K L : Type} [TopologicalSpace E] [T2Space E] [TopologicalSpace K]
  [CompactSpace K] [T2Space K] [Fintype L] {S : Set E}
  (c : Cap S L) (f : C(K,E))
attribute [local instance] Disk.compact

abbrev Graph := {z : K × Disk L // f z.1 = c.chart z.2}

instance compactGraph : CompactSpace (c.Graph f) :=
  isCompact_iff_compactSpace.mp (isClosed_eq (by fun_prop) (by fun_prop)).isCompact

def sur (S : Set E) (f : C(K,E)) (c : Cap S L) :
    C(↥(f ⁻¹' S) ⊕ c.Graph f,K) :=
  ⟨Sum.elim (fun z => z.val) (fun z => z.val.1),
    continuous_subtype_val.sumElim (continuous_subtype_val.fst)⟩

theorem quotient (h : IsClosed S) (hf : ∀ z, f z ∈ S ∨ f z ∈ range c.chart) :
    IsQuotientMap (sur S f c) := by
  letI : CompactSpace ↥(f ⁻¹' S) :=
    isCompact_iff_compactSpace.mp (h.preimage f.continuous).isCompact
  refine IsQuotientMap.of_surjective_continuous ?_ (sur _ _ _).continuous
  intro z
  rcases hf z with hz|⟨v,hv⟩
  · exact ⟨.inl ⟨z,hz⟩,rfl⟩
  · exact ⟨.inr ⟨(z,v),hv.symm⟩,rfl⟩

omit [T2Space E] [CompactSpace K] [T2Space K] in
theorem edge_of_mem (z : c.Graph f) (h : f z.val.1 ∈ S) : ‖z.val.2.val‖ = 1 := by
  rw [z.property] at h
  exact le_antisymm (Disk.bound _) (le_of_not_gt (fun e => c.interior _ e h))

theorem glued {T : Type} [TopologicalSpace T] (h : IsClosed S)
    (hf : ∀ z, f z ∈ S ∨ f z ∈ range c.chart)
    (u : C(K,T)) (w : C(c.Graph f,T))
    (hw : ∀ z : c.Graph f, ‖z.val.2.val‖ = 1 → w z = u z.val.1) :
    ∃ U : C(K,T), (∀ x, f x ∈ S → U x = u x) ∧ (∀ z : c.Graph f, U z.val.1 = w z) := by
  let b : C(↥(f ⁻¹' S) ⊕ c.Graph f,T) :=
    ⟨Sum.elim (fun z => u z.val) w,
      (u.continuous.comp continuous_subtype_val).sumElim w.continuous⟩
  have hb : Function.FactorsThrough b (sur S f c) := by
    rintro (a|a) (d|d) e
    · exact congrArg u e
    · change a.val = d.val.1 at e
      exact (congrArg u e).trans (hw _ (c.edge_of_mem f d (e ▸ a.property))).symm
    · change a.val.1 = d.val at e
      exact (hw _ (c.edge_of_mem f a (e.symm ▸ d.property))).trans (congrArg u e)
    · change a.val.1 = d.val.1 at e
      by_cases h₀ : f a.val.1 ∈ S
      · exact (hw a (c.edge_of_mem f a h₀)).trans ((congrArg u e).trans
          (hw d (c.edge_of_mem f d (e ▸ h₀))).symm)
      have A : ‖a.val.2.val‖ < 1 :=
        lt_of_le_of_ne (Disk.bound _) fun H => h₀ (a.property.symm ▸ c.edge _ H)
      have D : ‖d.val.2.val‖ < 1 := by
        apply lt_of_le_of_ne (Disk.bound _)
        intro H
        exact h₀ (by rw [e,d.property]; exact c.edge _ H)
      have v := c.inj _ _ A D (a.property.symm.trans ((congrArg f e).trans d.property))
      exact congrArg w (Subtype.ext (Prod.ext e v))
  let Q := c.quotient f h hf
  let U := Q.lift b hb
  have E (z) : U (sur S f c z) = b z := DFunLike.congr_fun (Q.lift_comp b hb) z
  exact ⟨U,fun x hx => E (.inl ⟨x,hx⟩),fun z => E (.inr z)⟩

end Cap

end Barratt.Cellular

end

/-! A relative cellular approximation step by explicit perturbation and
radial projection. No triangulation of the target is required. -/
noncomputable section
namespace Barratt.Cellular

open scoped unitInterval
open Set Topology

namespace Cap
variable {E K L : Type} [TopologicalSpace E] [T2Space E] [TopologicalSpace K]
  [CompactSpace K] [T2Space K] [Fintype L] {S : Set E}
  (c : Cap S L) (f : C(K,E))

theorem remove (h : IsClosed S) (hf : ∀ z, f z ∈ S ∨ f z ∈ range c.chart)
    (d : Height.Avoid K L) :
    ∃ g : C(K,E), (∀ x, g x ∈ S) ∧ f.HomotopicRel g (f ⁻¹' S) := by
  let V : C(c.Graph f,L → ℝ) := ⟨fun z => Disk.field z.val.2,by fun_prop⟩
  obtain ⟨w,_,hw⟩ := c.glued f h hf (ContinuousMap.const _ 0) V
    (fun z hz => Disk.field_edge _ hz)
  obtain ⟨a,η,hη,_,ha,hb⟩ := d (1/8) (by norm_num) w
  have hn (z : c.Graph f) : Disk.kick z.val.2 (a z.val.1) ≠ 0 := by
    apply Disk.kick_ne
    · obtain ⟨i,hi⟩ := hb z.val.1
      intro hz
      simp only [hz,Pi.zero_apply,abs_zero] at hi
      exact hη.not_ge hi
    · change ‖a z.val.1 - V z‖ < 1/8
      rw [← hw z,pi_norm_lt_iff (by norm_num : (0:ℝ) < 1/8)]
      intro i
      simpa only [Pi.sub_apply,Real.norm_eq_abs] using ha z.val.1 i
  let v : C(c.Graph f × I,E) :=
    ⟨fun z => c.chart (Disk.move z.1.val.2 (a z.1.val.1) z.2),
      c.chart.continuous.comp (Disk.move_cont (by fun_prop) (by fun_prop) continuous_snd
        (fun z => hn z.1))⟩
  let b : C(K,C(I,E)) := ⟨fun x => ContinuousMap.const _ (f x),by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact f.continuous.comp continuous_fst⟩
  obtain ⟨U,hu,hv⟩ := c.glued f h hf b v.curry (by
    intro z hz
    apply ContinuousMap.ext
    intro t
    change c.chart (Disk.move z.val.2 (a z.val.1) t) = f z.val.1
    rw [Disk.move_edge _ _ _ hz,z.property])
  refine ⟨⟨fun x => U x 1,by fun_prop⟩,?_,?_⟩
  · intro x
    change U x 1 ∈ S
    rcases hf x with hx|⟨y,hy⟩
    · rw [hu x hx]
      exact hx
    · let z : c.Graph f := ⟨(x,y),hy.symm⟩
      change U z.val.1 1 ∈ S
      rw [hv z]
      exact c.edge _ (Disk.move_end _ _ (hn z))
  · refine ⟨{ toFun := fun z => U z.2 z.1
              continuous_toFun := by fun_prop
              map_zero_left := ?_
              map_one_left := fun _ => rfl
              prop' := ?_ }⟩
    · intro x
      rcases hf x with hx|⟨y,hy⟩
      · rw [hu x hx]; rfl
      · let z : c.Graph f := ⟨(x,y),hy.symm⟩
        change U z.val.1 0 = f z.val.1
        rw [hv z]
        change c.chart (Disk.move z.val.2 (a z.val.1) 0) = f z.val.1
        rw [Disk.move_start,z.property]
    · intro t x hx
      change U x t = f x
      rw [hu x hx]
      rfl

end Cap

end Barratt.Cellular

end

/-! Relative cell structures and the removal of maximal cells. -/
noncomputable section
namespace Barratt.Cellular

open Set

/-- A finite family of disks relative to a distinguished subspace.
The dimensions may vary with the index. The boundary of each disk is
contained in the distinguished subspace and smaller cells. -/
structure Cells {E : Type} [TopologicalSpace E] (S : Set E)
    {C : Type} (L : C → Type) [∀ i, Fintype (L i)] where
  chart (i : C) : C(Disk (L i),E)
  cover (x : E) : x ∈ S ∨ ∃ i, ∃ v : Disk (L i), ‖v.val‖ < 1 ∧ chart i v = x
  off (i : C) (v : Disk (L i)) : ‖v.val‖ < 1 → chart i v ∉ S
  sep (i j : C) (v : Disk (L i)) (w : Disk (L j)) :
    ‖v.val‖ < 1 → ‖w.val‖ < 1 → chart i v = chart j w → i = j
  inj (i : C) (v w : Disk (L i)) :
    ‖v.val‖ < 1 → ‖w.val‖ < 1 → chart i v = chart i w → v = w
  dim (i j : C) (v : Disk (L i)) (w : Disk (L j)) :
    ‖w.val‖ < 1 → chart i v = chart j w →
      Fintype.card (L j) ≤ Fintype.card (L i)
  drop (i j : C) (v : Disk (L i)) (w : Disk (L j)) :
    ‖v.val‖ = 1 → ‖w.val‖ < 1 → chart i v = chart j w →
      Fintype.card (L j) < Fintype.card (L i)

namespace Cells

variable {E C : Type} [TopologicalSpace E] {S : Set E}
  {L : C → Type} [∀ i, Fintype (L i)] (d : Cells S L)
attribute [local instance] Disk.compact

def skeleton (s : Finset C) : Set E := S ∪ ⋃ i ∈ s, range (d.chart i)

theorem mem (s : Finset C) (x : E) :
    x ∈ d.skeleton s ↔ x ∈ S ∨ ∃ i ∈ s, ∃ v, d.chart i v = x := by
  simp only [skeleton,mem_union,mem_iUnion,mem_range,exists_prop]

theorem closed [T2Space E] (s : Finset C) (h : IsClosed S) :
    IsClosed (d.skeleton s) :=
  h.union (s.finite_toSet.isClosed_biUnion (fun i _ => (isCompact_range (d.chart i).continuous).isClosed))

def Down (L : C → Type) [∀ i, Fintype (L i)] (s : Finset C) : Prop :=
  ∀ i ∈ s, ∀ j, Fintype.card (L j) < Fintype.card (L i) → j ∈ s

variable [DecidableEq C] {s : Finset C} {i : C}

theorem below (hs : Down L s) (hi : i ∈ s) (v : Disk (L i)) (hv : ‖v.val‖ = 1) :
    d.chart i v ∈ d.skeleton (s.erase i) := by
  rw [mem]
  rcases d.cover (d.chart i v) with h|⟨j,w,hw,e⟩
  · exact .inl h
  have g := d.drop i j v w hv hw e.symm
  have b : j ≠ i := by rintro rfl; exact lt_irrefl _ g
  exact .inr ⟨j,Finset.mem_erase.mpr ⟨b,hs i hi j g⟩,w,e⟩

def maximal (hs : Down L s) (hi : i ∈ s)
    (hm : ∀ j ∈ s, Fintype.card (L j) ≤ Fintype.card (L i)) :
    Cap (d.skeleton (s.erase i)) (L i) where
  chart := d.chart i
  edge := d.below hs hi
  inj := d.inj i
  interior v hv h := by
    rcases (d.mem _ _).mp h with a|⟨j,hj,w,e⟩
    · exact d.off _ _ hv a
    rcases Finset.mem_erase.mp hj with ⟨ne,u⟩
    rcases (Disk.bound w).eq_or_lt with g|g
    · exact (hm j u).not_gt (d.drop _ _ _ _ g hv e)
    · exact ne (d.sep j i w v g hv e)

theorem erase_down (hs : Down L s) (hm : ∀ j ∈ s, Fintype.card (L j) ≤ Fintype.card (L i)) :
    Down L (s.erase i) := by
  intro j hj k hk
  have h := (Finset.mem_erase.mp hj).2
  exact Finset.mem_erase.mpr ⟨by rintro rfl; exact (hm j h).not_gt hk,hs j h k hk⟩

end Cells

end Barratt.Cellular

end

/-! Compact parameter spaces of sufficiently small dimension can be
homotoped off every cell, relative to points already in the subspace. -/
noncomputable section
namespace Barratt.Cellular

open Set Function

theorem rel_mono {E K : Type} [TopologicalSpace E] [TopologicalSpace K]
    {f g : C(K,E)} {U V : Set K} (h : f.HomotopicRel g V) (e : U ⊆ V) : f.HomotopicRel g U := by
  obtain ⟨H⟩ := h
  exact ⟨{ toContinuousMap := H.toContinuousMap
           map_zero_left := H.apply_zero
           map_one_left := H.apply_one
           prop' := fun t _ hx => H.eq_fst t (e hx) }⟩

namespace Cells
variable {E K C : Type} [TopologicalSpace E] [T2Space E] [TopologicalSpace K]
  [CompactSpace K] [T2Space K] {S : Set E} {L : C → Type} [∀ i, Fintype (L i)] (d : Cells S L)

theorem reduce (h : IsClosed S) (dim : ∀ i, Height.Avoid K (L i)) (s : Finset C)
    (hs : Down L s) (f : C(K,E)) (hf : ∀ x, f x ∈ d.skeleton s) :
    ∃ g : C(K,E), (∀ x, g x ∈ S) ∧ f.HomotopicRel g (f ⁻¹' S) := by
  classical
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · exact ⟨f,fun x => by simpa [skeleton] using hf x,ContinuousMap.HomotopicRel.refl f⟩
    obtain ⟨i,hi,hm⟩ := s.exists_max_image (fun i => Fintype.card (L i)) hne
    let a := d.maximal hs hi hm
    have e (x : K) : f x ∈ d.skeleton (s.erase i) ∨ f x ∈ range a.chart := by
      rcases (d.mem _ _).mp (hf x) with u|⟨j,hj,v,hv⟩
      · exact .inl (.inl u)
      by_cases hj' : j = i
      · subst j; exact .inr ⟨v,hv⟩
      · exact .inl ((d.mem _ _).mpr (.inr ⟨j,Finset.mem_erase.mpr ⟨hj',hj⟩,v,hv⟩))
    obtain ⟨g,hg,H⟩ := a.remove f (d.closed _ h) e (dim i)
    obtain ⟨u,hu,J⟩ := ih _ (Finset.erase_ssubset hi) (erase_down hs hm) g hg
    have r := rel_mono H (show f ⁻¹' S ⊆ f ⁻¹' d.skeleton (s.erase i) from fun _ hx => .inl hx)
    refine ⟨u,hu,r.trans (rel_mono J ?_)⟩
    intro x hx
    change g x ∈ S
    rw [← r.fst_eq_snd hx]
    exact hx

include d in
theorem approximate [Fintype C] (h : IsClosed S) (dim : ∀ i, Height.Avoid K (L i))
    (f : C(K,E)) :
    ∃ g : C(K,E), (∀ x, g x ∈ S) ∧ f.HomotopicRel g (f ⁻¹' S) := by
  refine d.reduce h dim Finset.univ (fun _ _ _ _ => Finset.mem_univ _) f ?_
  intro x
  rcases d.cover (f x) with a|⟨i,v,_,e⟩
  · exact .inl a
  exact (d.mem _ _).mpr (.inr ⟨i,Finset.mem_univ _,v,e⟩)

end Cells

end Barratt.Cellular

end
