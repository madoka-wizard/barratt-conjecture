import Barratt.AS.HigherProps
import Barratt.AS.Raise

/-! Derivation rule for integral lifts on smash products. Only a
formula for the proposed result after pullback to the product is needed. -/
noncomputable section
namespace Barratt.AS

variable {D E : Based} {R : Type} [Ring R] {n m k : ℕ}

theorem cross_support {u : Co D.carrier R} {v : Co E.carrier R}
    (hu : Germ D.pt u) (hv : Germ E.pt v) (x : D.carrier × E.carrier)
    (h : D.pair E x = (D.smash E).pt) : Germ x (cross u v) := by
  rcases x with ⟨x,y⟩
  rcases (D.smash_eq_base_iff E x y).mp h with rfl|rfl
  · exact (hu.pull (f := Prod.fst) (x := (D.pt,y)) continuous_fst.continuousAt).cup_left _
  · exact (hv.pull (f := Prod.snd) (x := (x,E.pt)) continuous_snd.continuousAt).cup_right _

variable [CompactSpace D.carrier] [T2Space D.carrier]
  [CompactSpace E.carrier] [T2Space E.carrier]

attribute [local instance] Based.smash_compact Based.smash_t2
  Based.susp_compact Based.susp_t2 Based.sus_compact Based.sus_t2

theorem Bock.smash {u : Red D R n} {v : Red E R m} {a : Co D.carrier R} {b : Co E.carrier R}
    (h : Bock D u.co a) (k : Bock E v.co b)
    {w : Co (D.smash E).carrier R} (hw : Germ (D.smash E).pt w)
    (e : Null (AS.pull (D.pair E) w - (cross a v.co + cross (twist u.co) b))) :
    Bock (D.smash E) (u.smash v).co w := by
  obtain ⟨i,j,hi,hj,he,hu,ha⟩ := h
  obtain ⟨l,r,hl,hr,hf,hv,hb⟩ := k
  apply supported_lift (smash_collapse D E) (u.smash v).base hw (cross i l)
    (cross j l + cross (twist i) r) (cross_support hi hl)
    (fun x hx => (cross_support hj hl x hx).add (cross_support hi.twist hr x hx))
  · have c := he.cross_left l
    have d := hf.cross_right (twist i)
    rw [sub_cross,nsmul_cross] at c
    rw [cross_sub,cross_nsmul] at d
    rw [d_cross i l hi.nil hl.nil,smul_add]
    exact c.plus d
  · rw [coeff_cross]
    exact (hu.cross_congr hv).chain (u.smash_pull v).flip
  · have ht := hu.twist
    rw [twist_sub,← coeff_twist] at ht
    rw [coeff_add,coeff_cross,coeff_cross]
    exact ((ha.cross_congr hv).plus (ht.cross_congr hb)).chain e.flip

theorem Bock.smash_integral_right {u : Red D R n} {a : Red D R k}
    (h : Bock D u.co a.co) (b : Red E ℤ m) :
    Bock (D.smash E) (u.smash (Red.change (red R) b)).co
      (a.smash (Red.change (red R) b)).co := by
  apply Bock.smash h (Bock.integral b) (Red.smash _ _).base
  rw [cross_zero,add_zero]
  exact Red.smash_pull _ _

theorem Bock.smash_integral_neg {u : Red D R n} {a : Red D R k}
    (h : Bock D u.co (-a.co)) (b : Red E ℤ m) :
    Bock (D.smash E) (u.smash (Red.change (red R) b)).co
      (-(a.smash (Red.change (red R) b)).co) := by
  apply Bock.smash h (Bock.integral b) (Red.smash _ _).base.neg
  rw [cross_zero,add_zero,neg_cross,pull_neg]
  exact (Red.smash_pull _ _).neg_both

theorem Bock.even_neg {a : Red D R n} {b : Red D R m} (h : Bock D a.co (-b.co)) (k : ℕ) :
    Bock (D.susp (2*k)) (a.susp (2*k)).co (-(b.susp (2*k)).co) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ]
    exact Bock.sus (a := (a.susp (2*k)).sus) (b := (b.susp (2*k)).sus) (Bock.sus_neg ih)

end Barratt.AS
