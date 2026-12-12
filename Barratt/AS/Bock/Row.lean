import Barratt.AS.Oriented
import Barratt.Hit.Order

/-! The two nonzero connecting maps on the four letters with signs
fixed by the cone parameter of Moore2. -/
noncomputable section
namespace Barratt.AS
open UpperSlot
attribute [local instance] Y_compact Y_t2 circle_compact circle_t2 Moore2_compact Moore2_t2
  HP2_compact HP2_t2 upper_compact upper_t2 Based.sus_compact Based.sus_t2
  Based.smash_compact Based.smash_t2 Based.susp_compact Based.susp_t2

variable {R : Type} [Ring R]

namespace Letters
variable (l : Letters R)

def d : Red TopA R 28 := (l.i.sus.smash (Red.pre UpperSlot.p l.p)).susp 18
def dY : Red Y R 28 := Red.pre q l.d

end Letters

namespace Oriented
variable (l : Oriented R)

theorem on_row {m : ℕ} (u : Red HP2 R m) (hu : IntegrallyClosed u) :
    Bock Y ((l.j.smash u).susp 18).co
      (-(Red.pre q ((l.i.sus.smash u).susp 18)).co) := by
  have h : Bock (Moore2.smash HP2) (l.j.smash u).co (-((upMoore l.j).smash u).co) := by
    apply Bock.smash l.moore hu.zero (Red.smash _ _).base.neg
    rw [cross_zero,add_zero,neg_cross,pull_neg]
    exact (Red.smash_pull _ _).neg_both
  have e := Red.smash_restrict pinchMoore (copy HP2) (Based.smashRight pinchMoore HP2)
    (fun _ _ => rfl) l.i.sus u
  rw [Red.pre_copy] at e
  have h' := Red.susp_restrict _ _ _ e 18
  exact (h.even_neg 9).congr (Null.myself _) h'.flip.neg_both

theorem on_a : Bock Y l.a.co (-l.bY.co) := l.on_row _ l.hp

theorem on_c : Bock Y l.c.co (-l.dY.co) := l.on_row _ (l.cell.pre UpperSlot.p)

theorem int_b : IntegrallyClosed l.b := (l.lower.sus.smash l.hp).susp 18

theorem int_d : IntegrallyClosed l.d := (l.lower.sus.smash (l.cell.pre UpperSlot.p)).susp 18

theorem int_bY : IntegrallyClosed l.bY := l.int_b.pre q

theorem int_dY : IntegrallyClosed l.dY := l.int_d.pre q

theorem on_sus_a : Bock X l.a.sus.co l.bY.sus.co := Bock.sus_neg l.on_a

theorem on_sus_c : Bock X l.c.sus.co l.dY.sus.co := Bock.sus_neg l.on_c

end Oriented
end Barratt.AS

end

/-! The signed Bockstein of the actual detector. The output order is
(0,2) | (1,3), where time 0 is latest. The final formula is
ccbb - dcab - cdab in these orientations. -/
noncomputable section
namespace Barratt.AS
open Hit

attribute [local instance] top_compact top_t2 Y_compact Y_t2
  Based.sus_compact Based.sus_t2 Based.smash_compact Based.smash_t2 Based.susp_compact Based.susp_t2

variable {R : Type} [Ring R]

namespace Red
variable {D : Based} {n : ℕ}

def diff (u v : Red D R n) : Red D R n :=
  ⟨u.co-v.co,u.dim.sub v.dim,u.closed.sub v.closed,u.base.sub v.base⟩

@[simp] theorem diff_co (u v : Red D R n) : (u.diff v).co = u.co - v.co := rfl

variable [CompactSpace D.carrier] [T2Space D.carrier]

theorem sus_diff (u v : Red D R n) :
    Null ((u.diff v).sus.co - (u.sus.co-v.sus.co)) := by
  apply (sus_collapse D).null_of_pull ((u.diff v).sus.base.sub (u.sus.base.sub v.sus.base))
  rw [pull_sub,pull_sub]
  have h := (u.diff v).raise_pull
  rw [diff_co,raise_sub] at h
  exact h.chain (u.raise_pull.minus v.raise_pull).flip

theorem susp_diff (u v : Red D R n) (k : ℕ) :
    Null (((u.diff v).susp k).co - ((u.susp k).co - (v.susp k).co)) := by
  induction k with
  | zero => exact Null.myself _
  | succ k ih =>
    exact (Red.sus_congr _ ((u.susp k).diff (v.susp k)) ih).chain
      (sus_diff (u.susp k) (v.susp k))

end Red

namespace Letters
variable (l : Letters R)

def ccbb : Red Root R 102 := (l.b.smash l.c).smash (l.bY.smash l.c)
def dcab : Red Root R 102 := (l.b.smash l.c).smash (l.a.smash l.dY)
def cdab : Red Root R 102 := (l.b.smash l.dY).smash (l.a.smash l.c)
def cadb : Red Root R 102 := (l.b.smash l.a).smash (l.dY.smash l.c)
def cabd : Red Root R 102 := (l.d.smash l.a).smash (l.bY.smash l.c)
def cabb : Red Root R 98 := (l.b.smash l.a).smash (l.bY.smash l.c)

def row : Red Root R 102 := (l.ccbb.diff l.dcab).diff l.cdab

end Letters

namespace Oriented
variable (l : Oriented R)

theorem first_pair : Bock (TopA.smash Y) (l.b.smash l.c).co (-(l.b.smash l.dY).co) := by
  apply Bock.smash l.int_b.zero l.on_c (Red.smash _ _).base.neg
  rw [zero_cross,zero_add,l.b.dim.twist_even rfl,cross_neg,pull_neg]
  exact (Red.smash_pull _ _).neg_both

theorem second_pair : Bock (Y.smash Y) (l.a.smash l.c).co
    ((l.a.smash l.dY).co - (l.bY.smash l.c).co) := by
  apply Bock.smash l.on_a l.on_c ((Red.smash _ _).base.sub (Red.smash _ _).base)
  rw [l.a.dim.twist_odd rfl,neg_cross,neg_cross,cross_neg,neg_neg,pull_sub,
    neg_add_eq_sub]
  exact (Red.smash_pull _ _).minus (Red.smash_pull _ _)

theorem on_ambient : Bock Root (ambient l.toLetters).co l.row.co := by
  apply Bock.smash l.first_pair l.second_pair l.row.base
  unfold Letters.row Letters.ccbb Letters.dcab Letters.cdab
  rw [Red.diff_co,Red.diff_co,pull_sub,pull_sub,(l.b.smash l.c).dim.twist_odd rfl,
    neg_cross,neg_cross,cross_sub,neg_sub,neg_add_eq_sub]
  exact ((Red.smash_pull _ _).minus (Red.smash_pull _ _)).minus (Red.smash_pull _ _)

theorem on_sensor : Bock Goal (sensor l.toLetters).co
    (((l.ccbb.susp 4).co - (l.dcab.susp 4).co) - (l.cdab.susp 4).co) := by
  have e := (l.ccbb.diff l.dcab).susp_diff l.cdab 4
  exact (l.on_ambient.even 2).congr (Null.myself _)
    (e.chain ((l.ccbb.susp_diff l.dcab 4).minus (Null.myself _)))

end Oriented
end Barratt.AS

end
