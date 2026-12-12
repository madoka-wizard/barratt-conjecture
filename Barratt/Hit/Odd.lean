import Barratt.AS.Orbit.Lift

/-! The mod-four edge identity holds for any actual extension.
Consequently the pair selected by the ordered test must have
nonzero reduction modulo two if the eighth multiple vanishes. -/
noncomputable section
namespace Barratt.Hit.Extension
open AS

attribute [local instance] over_compact Y_compact Y_t2 top_compact top_t2
  Based.smash_compact Based.smash_t2 Based.susp_compact Based.susp_t2

theorem geometric_edge {k : ℕ} (f : Extension k) (v : Oriented (ZMod 4)) :
    Exact (f.edge v.geometric) := by
  let l := v.geometric.toLetters
  let g := Based.thenMap f.window.run Orbit.organize
  have e := Orbit.edge_mod_four g (Orbit.ofLetters_good l) (Orbit.quiet_rest l)
    (Orbit.geometric_line v) (over_vanish k F₂ (n := 100) (by decide))
    (over_vanish k F₂ (n := 101) (by decide))
  rw [← zero_value]
  change AS.back (Orbit.organize.f.comp f.window.run.f) (value (Orbit.ofLetters l).sum) = 0 at e
  rw [← AS.back_comp,Orbit.Data.sum] at e
  simp only [map_add,
    (Orbit.read_left l).back_eq,(Orbit.read_middle l).back_eq,(Orbit.read_right l).back_eq] at e
  rw [AS.back_value,AS.back_value,AS.back_value] at e
  change value (f.measure l.ccbb + (f.measure l.cadb + f.measure l.cabd)) = 0
  rw [map_add,map_add]
  rw [add_comm,add_assoc] at e
  exact e

theorem odd (f : Extension 3) (v : Oriented (ZMod 4)) :
    ¬ Exact (coeff modTwo (f.measure v.geometric.dcab)) := by
  intro hp
  have hg := zero_value.mpr (reduce_exact _ hp)
  rw [map_nsmul] at hg
  apply f.forced v.geometric 2 rfl (by decide) (by decide)
  rw [← zero_value,f.defect_value,zero_value.mpr (f.geometric_edge v),hg,sub_zero]

theorem eight_ne_of_pair (h : ∀ f : Extension 3,
    Exact (coeff modTwo (f.measure Oriented.mod4.geometric.dcab))) :
    Actual.x ^ 8 ≠ 1 := by
  intro e
  obtain ⟨f⟩ := extend (k := 3) e
  exact f.odd _ (h f)

end Barratt.Hit.Extension
