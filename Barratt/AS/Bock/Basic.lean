import Barratt.Topology.MooreDiff

/-! Integral cochain representatives for a Bockstein divided by four.
The representatives are supported away from the basepoint. Both target
cochains may be prescribed up to equality of germs. -/
noncomputable section
namespace Barratt.AS

abbrev red (R : Type) [Ring R] := Int.castRingHom R

variable {X Y R : Type} [Ring R]

theorem pull_neg (f : X → Y) (v : Co Y R) : pull f (-v) = -pull f v := rfl
theorem coeff_zero (φ : ℤ →+* R) : coeff φ (0 : Co X ℤ) = 0 := funext fun _ => map_zero φ

variable [TopologicalSpace X]

theorem Null.finish {u v : Co X R} (a : Null (u - v)) (b : Null v) : Null u := by
  simpa only [sub_add_cancel] using a.add b

theorem Null.plus {u v w z : Co X R} (a : Null (u - v)) (b : Null (w - z)) :
    Null (u+w-(v+z)) := by
  rw [← sub_add_sub_comm]; exact a.add b

theorem Null.minus {u v w z : Co X R} (a : Null (u - v)) (b : Null (w - z)) :
    Null (u-w-(v-z)) := by
  rw [sub_sub_sub_comm]; exact a.sub b

theorem Null.neg_both {u v : Co X R} (a : Null (u - v)) : Null (-u - -v) := by
  rw [neg_sub_neg]; exact a.flip

theorem Null.myself (u : Co X R) : Null (u-u) := by rw [sub_self]; exact Null.zero

variable {D E : Based}

/-- An integral lift and the integral cochain obtained by dividing
its differential by four, with their chosen reductions. -/
def Bock (D : Based) (u v : Co D.carrier R) : Prop :=
  ∃ a b : Co D.carrier ℤ, Germ D.pt a ∧ Germ D.pt b ∧
    Null (d a - 4 • b) ∧ Null (coeff (red R) a - u) ∧ Null (coeff (red R) b - v)

namespace Bock
variable {u v w z : Co D.carrier R}

theorem congr (h : Bock D u v) (a : Null (u-w)) (b : Null (v-z)) : Bock D w z := by
  obtain ⟨i,j,hi,hj,he,hu,hv⟩ := h
  exact ⟨i,j,hi,hj,he,hu.chain a,hv.chain b⟩

theorem neg (h : Bock D u v) : Bock D (-u) (-v) := by
  obtain ⟨i,j,hi,hj,he,hu,hv⟩ := h
  exact ⟨-i,-j,hi.neg,hj.neg,by rw [d_neg,smul_neg]; exact he.neg_both,
    by rw [coeff_neg]; exact hu.neg_both,by rw [coeff_neg]; exact hv.neg_both⟩

theorem pull (h : Bock D u v) (f : E.Map D) :
    Bock E (AS.pull f.f u) (AS.pull f.f v) := by
  obtain ⟨i,j,hi,hj,he,hu,hv⟩ := h
  refine ⟨AS.pull f.f i,AS.pull f.f j,
    Germ.pull (f := f.f) (by rwa [f.base]) f.f.continuous.continuousAt,
    Germ.pull (f := f.f) (by rwa [f.base]) f.f.continuous.continuousAt,?_,?_,?_⟩
  · rw [d_pull,← pull_nsmul,← pull_sub]; exact he.pull f.f.continuous
  · rw [coeff_pull,← pull_sub]; exact hu.pull f.f.continuous
  · rw [coeff_pull,← pull_sub]; exact hv.pull f.f.continuous

theorem integral {n : ℕ} (a : Red D ℤ n) :
    Bock D (Red.change (red R) a).co 0 :=
  ⟨a.co,0,a.base,Germ.zero,by rw [smul_zero,sub_zero]; exact a.closed,Null.myself _,
    by rw [coeff_zero]; exact Null.myself _⟩

end Bock

theorem supported_lift {q : C(X,D.carrier)} [CompactSpace X]
    [CompactSpace D.carrier] [T2Space D.carrier] (hq : Collapse q D.pt)
    {u v : Co D.carrier R} (hu : Germ D.pt u) (hv : Germ D.pt v)
    (a b : Co X ℤ) (ha : ∀ x, q x = D.pt → Germ x a)
    (hb : ∀ x, q x = D.pt → Germ x b)
    (he : Null (d a - 4 • b)) (h : Null (coeff (red R) a - pull q u))
    (k : Null (coeff (red R) b - pull q v)) : Bock D u v := by
  obtain ⟨i,hi,ei⟩ := hq.descent ha
  obtain ⟨j,hj,ej⟩ := hq.descent hb
  refine ⟨i,j,hi,hj,?_,?_,?_⟩
  · apply hq.null_of_pull (hi.d.sub (hj.nsmul _))
    rw [pull_sub,← d_pull,pull_nsmul]
    have m := ei.d
    rw [d_sub] at m
    have r := ej.nsmul 4
    rw [smul_sub] at r
    exact (m.minus r).finish he
  · apply hq.null_of_pull ((hi.coeff _).sub hu)
    rw [pull_sub,← coeff_pull]
    have m := ei.coeff (red R)
    rw [coeff_sub] at m
    exact m.chain h
  · apply hq.null_of_pull ((hj.coeff _).sub hv)
    rw [pull_sub,← coeff_pull]
    have m := ej.coeff (red R)
    rw [coeff_sub] at m
    exact m.chain k

end Barratt.AS
