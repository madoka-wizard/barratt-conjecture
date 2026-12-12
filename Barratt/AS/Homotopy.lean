import Barratt.AS.Near
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Tactic.Choose

/-! Compact parameter spaces suffice. A finite subcover gives a common
time window in which the cochain prism has zero error as a germ.
Connectedness of the parameter space patches those windows. -/
namespace Barratt.AS
open Filter Set Topology

variable {X Y T R : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
  [AddCommGroup R] [CompactSpace X]

theorem uniform_prism (H : C(T × X,Y)) {v : Co Y R} (hv : Null v) (t : T) :
    ∀ᶠ s in 𝓝 t, Null (prism (fun x => H (t,x)) (fun x => H (s,x)) v) := by
  have hep (x : X) : ∃ U ∈ 𝓝 t, ∃ V ∈ 𝓝 x, IsOpen V ∧ Van (H '' (U ×ˢ V)) v := by
    obtain ⟨S,hS,hs⟩ := hv (H (t,x))
    obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp
      (H.continuous.continuousAt.preimage_mem_nhds hS)
    refine ⟨U,hU,interior V,interior_mem_nhds.mpr hV,isOpen_interior,hs.mono ?_⟩
    rintro _ ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
    exact h ⟨ha,interior_subset hb⟩
  choose U hU V hV op van using hep
  obtain ⟨s,_,hs⟩ := isCompact_univ.elim_nhds_subcover V (fun x _ => hV x)
  filter_upwards [(biInter_finset_mem s).mpr (fun i _ => hU i)] with a ha
  intro x
  obtain ⟨z,hz,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact ⟨V z,(op z).mem_nhds hx,(van z).prism
    (fun y hy => ⟨(t,y),⟨mem_of_mem_nhds (hU z),hy⟩,rfl⟩)
    (fun y hy => ⟨(a,y),⟨mem_iInter₂.mp ha z hz,hy⟩,rfl⟩)⟩

theorem homotopy_sub [PreconnectedSpace T] (H : C(T × X,Y)) {v : Co Y R}
    (hv : Closed v) (a b : T) :
    Exact (AS.pull (fun x => H (b,x)) v - AS.pull (fun x => H (a,x)) v) := by
  let F : T → Co X R := fun t => AS.pull (fun x => H (t,x)) v
  apply isPreconnected_univ.induction₂ (fun s t => Exact (F t - F s)) _ _ _ (mem_univ a)
    (mem_univ b)
  · intro s _
    rw [nhdsWithin_univ]
    filter_upwards [uniform_prism H hv s] with t ht
    refine ⟨prism (fun x => H (s,x)) (fun x => H (t,x)) v,?_⟩
    unfold F
    rw [← prism_formula,add_sub_cancel_left]
    exact ht
  · intro s t r _ _ _ h₁ h₂
    simpa only [sub_add_sub_cancel] using h₂.add h₁
  · intro s t _ _ h
    simpa only [neg_sub] using h.neg

theorem Closed.homotopic {v : Co Y R} (hv : Closed v) {f g : C(X,Y)} (h : f.Homotopic g) :
    Exact (AS.pull g v - AS.pull f v) := by
  obtain ⟨H⟩ := h
  have e := homotopy_sub H.toContinuousMap hv 0 1
  have h₀ : (fun x => H.toContinuousMap (0,x)) = f := funext H.apply_zero
  have h₁ : (fun x => H.toContinuousMap (1,x)) = g := funext H.apply_one
  rwa [h₀,h₁] at e

theorem Closed.homotopy_iff {v : Co Y R} (hv : Closed v) {f g : C(X,Y)}
    (h : f.Homotopic g) : Exact (AS.pull f v) ↔ Exact (AS.pull g v) :=
  (hv.homotopic h).iff_of_sub.symm

omit [CompactSpace X] in
theorem Closed.constant {v : Co Y R} (hv : Closed v) (y : Y) :
    Exact (AS.pull (fun _ : X => y) v) := by
  obtain ⟨S,hS,hs⟩ := hv y
  have hy := mem_of_mem_nhds hS
  refine ⟨AS.pull (fun _ => y) (front y v),?_⟩
  rw [d_pull]
  intro x
  refine ⟨univ,univ_mem,?_⟩
  intro l _
  change v (l.map (fun _ => y)) - d (front y v) (l.map (fun _ => y)) = 0
  exact hs (y :: l.map (fun _ => y)) (by simp [hy])

end Barratt.AS
