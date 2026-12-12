import Barratt.Steenrod.Exact
import Barratt.Steenrod.Certificates.CheckOp
import Barratt.Steenrod.Certificates.CheckP0
import Barratt.Steenrod.Certificates.CheckP1
import Barratt.Steenrod.Certificates.CheckP2
import Barratt.Steenrod.Certificates.CheckRanks

/-! The first three maps of a free Steenrod resolution of the
ground field, with exactness through internal degree 58. -/
noncomputable section
namespace Barratt.Steen
open AS

namespace Cert
open Free

theorem correct : Good book 58 :=
  ⟨by decide,all_le dims,all_le headInfo,all_le opPre59⟩

theorem ok1 : Legal book 58 f0 f1 := legal (by decide : 32 ≤ 58) fit1
theorem ok2 : Legal book 58 f1 f2 := legal (by decide : 40 ≤ 58) fit2
theorem ok3 : Legal book 58 f2 f3 := legal (by decide : 48 ≤ 58) fit3

def d1 := delta correct ok1
def d2 := delta correct ok2
def d3 := delta correct ok3

theorem ranges :
    (∀ g ∈ f1, 1 ≤ g.1 ∧ g.1 ≤ 32) ∧
    (∀ g ∈ f2, 2 ≤ g.1 ∧ g.1 ≤ 40) ∧
    (∀ g ∈ f3, 3 ≤ g.1 ∧ g.1 ≤ 48) := by decide +kernel

theorem ranks {t : ℕ} (e : t ≤ 58) :
    (t = 0 ∨ p0.rank book t = size book t f0) ∧
    p0.rank book t + p1.rank book t = size book t f1 ∧
    p1.rank book t + p2.rank book t = size book t f2 := by
  have g := all_le (n := 58) alignPre59 t e
  simp only [aligned,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at g
  exact ⟨g.1.1,g.1.2,g.2⟩

theorem exact0 {t : ℕ} (e : t ≤ 58) (a : 0 < t)
    {x : Pack} (hx : x ∈ (system f0).part t) :
    ∃ y ∈ (system f1).part t, d1.lin t y = x :=
  onto correct ok1 (step := step0) (pivot := pivot0) (all_le good0Pre59)
    e ((ranks e).1.resolve_left (by omega)) hx

theorem exact1 {t : ℕ} (e : t ≤ 58) (x : Pack) (hx : x ∈ (system f1).part t) :
    d1.lin t x = 0 ↔ ∃ y ∈ (system f2).part t, d2.lin t y = x :=
  exact_at correct ok1 ok2 comp1 (s₁ := step0) (v₁ := pivot0) (s₂ := step1) (v₂ := pivot1)
    (all_le good0Pre59) (all_le good1Pre59) e (ranks e).2.1 x hx

theorem exact2 {t : ℕ} (e : t ≤ 58) (x : Pack) (hx : x ∈ (system f2).part t) :
    d2.lin t x = 0 ↔ ∃ y ∈ (system f3).part t, d3.lin t y = x :=
  exact_at correct ok2 ok3 comp2 (s₁ := step1) (v₁ := pivot1) (s₂ := step2) (v₂ := pivot2)
    (all_le good1Pre59) (all_le good2Pre59) e (ranks e).2.2 x hx

end Cert

end Barratt.Steen
