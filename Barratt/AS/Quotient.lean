import Barratt.AS.Degree
import Barratt.AS.Homotopy
import Mathlib.Topology.Separation.Regular

/-! Descent of supported Alexander–Spanier cochains through a collapse.
A closed neighborhood of the exceptional point serves as a cutoff, so
arbitrary choices of lifts do not affect the germs. -/
noncomputable section
namespace Barratt.AS
open Filter Set Topology

variable {X Y R : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup R]

structure Collapse (q : C(X,Y)) (b : Y) : Prop where
  onto : Function.Surjective q
  off : ∀ x x', q x = q x' → q x = b ∨ x = x'

theorem open_zero (u : Co X R) : IsOpen {x | Germ x u} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨S,hS,hs⟩
  apply mem_of_superset (interior_mem_nhds.mpr hS)
  exact fun _ hy => ⟨S,mem_interior_iff_mem_nhds.mp hy,hs⟩

namespace Collapse
variable {q : C(X,Y)} {b : Y} (hq : Collapse q b)

private def back (y : Y) : X := (hq.onto y).choose
private theorem right (y : Y) : q (hq.back y) = y := (hq.onto y).choose_spec
private theorem left (x : X) (h : q x ≠ b) : hq.back (q x) = x :=
  ((hq.off x _ (hq.right (q x)).symm).resolve_left h).symm

variable [CompactSpace X] [T2Space Y]

theorem around {S : Set X} (hs : IsOpen S) {y : Y} (he : ∀ x, q x = y → x ∈ S) :
    ∃ V ∈ 𝓝 y, q ⁻¹' V ⊆ S := by
  refine ⟨(q '' Sᶜ)ᶜ,(q.continuous.isClosedMap _ hs.isClosed_compl).isOpen_compl.mem_nhds ?_,?_⟩
  · rintro ⟨x,hx,h⟩
    exact hx (he x h)
  · intro x hx
    by_contra ht
    exact hx ⟨x,ht,rfl⟩

include hq in
theorem null_of_pull {v : Co Y R} (hb : Germ b v) (hv : Null (pull q v)) : Null v := by
  intro y
  by_cases hy : y = b
  · rwa [hy]
  obtain ⟨x,rfl⟩ := hq.onto y
  obtain ⟨S,hS,hs⟩ := hv x
  obtain ⟨V,hV,e⟩ := around (q := q) isOpen_interior
    (y := q x) (S := interior S) (by
      intro z hz
      have ez := (hq.off x z hz.symm).resolve_left hy
      rw [← ez]
      exact mem_interior_iff_mem_nhds.mpr hS)
  refine ⟨V,hV,?_⟩
  intro l hl
  have hm : pull q v (l.map hq.back) = 0 := by
    apply hs
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    apply interior_subset
    apply e
    simpa only [mem_preimage,hq.right] using hl a ha
  have hid : (q ∘ hq.back) = id := funext hq.right
  simpa only [pull_apply,List.map_map,hid,List.map_id] using hm

include hq in
theorem closed_of_pull {v : Co Y R} (hb : Germ b v) (hv : Closed (pull q v)) : Closed v := by
  apply hq.null_of_pull hb.d
  rw [← d_pull]
  exact hv

include hq in
theorem descent [RegularSpace Y] {u : Co X R} (h : ∀ x, q x = b → Germ x u) :
    ∃ v : Co Y R, Germ b v ∧ Null (pull q v - u) := by
  classical
  obtain ⟨U,hU,e⟩ := around (q := q) (open_zero u) h
  obtain ⟨K,hK,kc,ku⟩ := exists_mem_nhds_isClosed_subset hU
  let v : Co Y R := fun l => if ∀ y ∈ l, y ∈ K then 0 else u (l.map hq.back)
  have hv : Germ b v := ⟨K,hK,fun _ hl => if_pos hl⟩
  refine ⟨v,hv,?_⟩
  intro x
  by_cases hx : q x = b
  · exact (Germ.pull (f := q) (hx.symm ▸ hv) q.continuous.continuousAt).sub (h x hx)
  have ne : q ⁻¹' ({b}ᶜ) ∈ 𝓝 x :=
    q.continuous.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hx)
  have hlift (l : List X) (hl : ∀ z ∈ l, z ∈ q ⁻¹' ({b}ᶜ)) :
      (l.map q).map hq.back = l := by
    rw [List.map_map]
    exact List.map_congr_left (g := id) (fun z hz => hq.left z (hl z hz)) |>.trans
      (List.map_id _)
  by_cases hk : q x ∈ K
  · obtain ⟨S,hS,hs⟩ := (show Germ x u from e (ku hk))
    refine ⟨S ∩ q ⁻¹' ({b}ᶜ),inter_mem hS ne,?_⟩
    intro l hl
    have hz := hs l fun z h => (hl z h).1
    rw [Pi.sub_apply,pull_apply]
    simp only [v,hlift l (fun z h => (hl z h).2),hz,ite_self,sub_zero]
  · have nk := q.continuous.continuousAt.preimage_mem_nhds (kc.isOpen_compl.mem_nhds hk)
    refine ⟨q ⁻¹' Kᶜ ∩ q ⁻¹' ({b}ᶜ),inter_mem nk ne,?_⟩
    intro l hl
    rw [Pi.sub_apply,pull_apply]
    simp only [v,hlift l (fun z h => (hl z h).2)]
    split
    · rename_i hK'
      have hempty : l = [] := by
        cases l with
        | nil => rfl
        | cons z l =>
          exact ((hl z List.mem_cons_self).1 (hK' (q z) (by simp))).elim
      subst l
      obtain ⟨t,ht⟩ := hq.onto b
      obtain ⟨S,_,hs⟩ := h t ht
      rw [hs [] (by simp),sub_zero]
    · exact sub_self _

include hq in
theorem descend_closed [RegularSpace Y] {u : Co X R} (hc : Closed u)
    (h : ∀ x, q x = b → Germ x u) :
    ∃ v : Co Y R, Closed v ∧ Germ b v ∧ Null (pull q v - u) := by
  obtain ⟨v,hb,hv⟩ := hq.descent h
  refine ⟨v,hq.closed_of_pull hb ?_,hb,hv⟩
  have ha := hv.d
  rw [d_sub] at ha
  have hh := ha.add hc
  rwa [sub_add_cancel] at hh

end Collapse
end Barratt.AS
