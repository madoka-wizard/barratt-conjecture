import Barratt.AS.Bock.Basic

/-! Suspension on cochains that need not be cocycles. Subtracting the
ramp of the differential restores the support at the upper end.
The suspension anticommutes with the Bockstein. -/
noncomputable section
namespace Barratt.AS
open Filter Set Topology
open scoped unitInterval

variable {X R S : Type} [Ring R] [Ring S]

def raiseCo (u : Co X R) := rise u - ramp (d u)

theorem ramp_sub (u v : Co X R) : ramp (u-v) = ramp u - ramp v := by
  rw [ramp,ramp,ramp,pull_sub,gate_sub]

theorem ramp_zero_co : ramp (0 : Co X R) = 0 := by
  funext l; simp [ramp,gate]

theorem raise_sub (u v : Co X R) : raiseCo (u-v) = raiseCo u - raiseCo v := by
  rw [raiseCo,raiseCo,raiseCo,rise_sub,d_sub,ramp_sub,sub_sub_sub_comm]

theorem raise_neg (u : Co X R) : raiseCo (-u) = -raiseCo u := by
  have he : raiseCo (0 : Co X R) = 0 := by simp [raiseCo,rise,ramp_zero_co]
  simpa only [zero_sub,he] using raise_sub 0 u

theorem ramp_nsmul (u : Co X R) (n : ℕ) : ramp (n • u) = n • ramp u := by
  rw [ramp,pull_nsmul,gate_nsmul]; rfl

theorem raise_nsmul (u : Co X R) (n : ℕ) : raiseCo (n • u) = n • raiseCo u := by
  rw [raiseCo,raiseCo,rise,rise,ramp_nsmul,d_nsmul,d_nsmul,ramp_nsmul,smul_sub]

theorem raise_d (u : Co X R) : d (raiseCo u) = -raiseCo (d u) := by
  simp [raiseCo,rise,ramp_zero_co]

theorem coeff_raise (φ : R →+* S) (u : Co X R) :
    coeff φ (raiseCo u) = raiseCo (coeff φ u) := by
  rw [raiseCo,raiseCo,coeff_sub,coeff_rise,ramp,coeff_gate,coeff_pull,coeff_d];rfl

variable [TopologicalSpace X] {x : X} {u : Co X R}

theorem Germ.ramp (h : Germ x u) (t : I) : Germ (t,x) (AS.ramp u) :=
  (h.pull (f := Prod.snd) (x := (t,x)) continuous_snd.continuousAt).gate _

theorem Germ.raiseCo (h : Germ x u) (t : I) : Germ (t,x) (AS.raiseCo u) :=
  (h.ramp t).d.sub (h.d.ramp t)

theorem Null.raiseCo (h : Null u) : Null (AS.raiseCo u) :=
  fun p => (h p.2).raiseCo p.1

theorem raise_end (hu : u [] = 0) (t : I) (ht : t = 0 ∨ t = 1) :
    Germ (t,x) (raiseCo u) := by
  rcases ht with rfl|rfl
  · have h : (upper X)ᶜ ∈ 𝓝 ((0:I),x) := by
      apply mem_of_superset ((isOpen_lt
        (show Continuous (fun p : I × X => (p.1:ℝ)) by fun_prop)
        (continuous_const (y := (1/2:ℝ)))).mem_nhds (by norm_num))
      exact fun p hp => not_lt_of_ge (le_of_lt (show (p.1:ℝ) < 1/2 from hp))
    exact (gate_outside h (u := pull Prod.snd u) hu).d.sub
      (gate_outside h (u := pull Prod.snd (d u)) rfl)
  · have h : upper X ∈ 𝓝 ((1:I),x) := by
      exact (isOpen_lt continuous_const
        (show Continuous (fun p : I × X => (p.1:ℝ)) by fun_prop)).mem_nhds (by norm_num)
    have a := (gate_inside h (pull Prod.snd u)).d
    rw [d_sub,d_pull] at a
    have e := a.sub (gate_inside h (pull Prod.snd (d u)))
    rw [sub_sub_sub_cancel_right] at e
    exact e

variable {D : Based} [CompactSpace D.carrier] [T2Space D.carrier]
  {n m : ℕ}

attribute [local instance] Based.sus_compact Based.sus_t2 Based.susp_compact Based.susp_t2

omit [CompactSpace D.carrier] [T2Space D.carrier] in
theorem raise_support {a : Co D.carrier R} (ha : Germ D.pt a) (z : I × D.carrier)
    (hz : D.meridian z = D.sus.pt) : Germ z (raiseCo a) := by
  rcases z with ⟨t,x⟩
  rcases (D.meridian_eq_base_iff t x).mp hz with h|h|h
  · exact raise_end ha.nil t (.inl h)
  · exact raise_end ha.nil t (.inr h)
  · subst x; exact ha.raiseCo t

theorem Red.raise_pull (a : Red D R n) : Null (AS.pull D.meridian a.sus.co - raiseCo a.co) := by
  have h : Null (ramp (d a.co)) := fun p => (a.closed p.2).ramp p.1
  rw [raiseCo,sub_sub_eq_add_sub]
  simpa only [add_sub_right_comm] using a.sus_pull.add h

theorem Bock.push_sus {a b : Co D.carrier R} (h : Bock D a b)
    {u v : Co D.sus.carrier R} (hu : Germ D.sus.pt u) (hv : Germ D.sus.pt v)
    (e : Null (AS.pull D.meridian u - raiseCo a))
    (f : Null (AS.pull D.meridian v - -raiseCo b)) : Bock D.sus u v := by
  obtain ⟨i,j,hi,hj,he,ha,hb⟩ := h
  apply supported_lift (sus_collapse D) hu hv (raiseCo i) (-raiseCo j)
    (raise_support hi) (fun x hx => (raise_support hj x hx).neg)
  · have m := he.raiseCo
    rw [raise_sub,raise_nsmul] at m
    rw [raise_d,smul_neg]
    exact m.neg_both
  · have m := ha.raiseCo
    rw [raise_sub] at m
    rw [coeff_raise]
    exact m.chain e.flip
  · have m := hb.raiseCo
    rw [raise_sub] at m
    rw [coeff_neg,coeff_raise]
    exact m.neg_both.chain f.flip

theorem Bock.sus {a : Red D R n} {b : Red D R m} (h : Bock D a.co b.co) :
    Bock D.sus a.sus.co (-b.sus.co) :=
  h.push_sus a.sus.base b.sus.base.neg a.raise_pull (by rw [pull_neg]; exact b.raise_pull.neg_both)

theorem Bock.sus_neg {a : Red D R n} {b : Red D R m} (h : Bock D a.co (-b.co)) :
    Bock D.sus a.sus.co b.sus.co :=
  h.push_sus a.sus.base b.sus.base a.raise_pull (by rw [raise_neg,neg_neg]; exact b.raise_pull)

theorem Bock.even {a : Red D R n} {b : Red D R m} (h : Bock D a.co b.co) (k : ℕ) :
    Bock (D.susp (2*k)) (a.susp (2*k)).co (b.susp (2*k)).co := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ]
    exact Bock.sus_neg (a := (a.susp (2*k)).sus) (b := (b.susp (2*k)).sus) (Bock.sus ih)

end Barratt.AS
