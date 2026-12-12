import Barratt.AS.BlockSwap
import Barratt.AS.Bock.Row

/-! Mod-two squares on spatial cocycles. Their indices are the
increase in cohomological degree. -/
noncomputable section
namespace Barratt.AS
open scoped unitInterval

variable {X Y : Type}

def sq (n i : ℕ) (u : Co X F₂) := if i ≤ n then higher (n-i) u u else 0

theorem sq_zero {n : ℕ} {u : Co X F₂} (h : Len (n+1) u) : sq n 0 u = u := by
  rw [sq,if_pos (Nat.zero_le _),Nat.sub_zero,higher_top h]

theorem sq_top (n : ℕ) (u : Co X F₂) : sq n n u = cup u u := by
  rw [sq,if_pos le_rfl,Nat.sub_self,higher_zero]

theorem sq_unstable {n i : ℕ} (h : n < i) (u : Co X F₂) : sq n i u = 0 := if_neg (not_le.mpr h)

theorem sq_pull (f : X → Y) (n i : ℕ) (u : Co Y F₂) :
    pull f (sq n i u) = sq n i (pull f u) := by
  unfold sq; split
  · rw [pull_higher]
  · rfl

theorem sq_len {n : ℕ} {u : Co X F₂} (h : Len (n+1) u) (i : ℕ) :
    Len (n+i+1) (sq n i u) := by
  unfold sq; split
  · rw [show n+i+1 = n+n-(n-i)+1 by omega]; exact higher_len h h _
  · exact Len.zero _

variable [TopologicalSpace X] {u v : Co X F₂} {x : X}

theorem Germ.sq (h : Germ x u) (n i : ℕ) : Germ x (AS.sq n i u) := by
  unfold AS.sq; split
  · exact h.higher_left _ _
  · exact Germ.zero

theorem Closed.sq [Nonempty X] (h : Closed u) (n i : ℕ) : Closed (AS.sq n i u) := by
  unfold AS.sq; split
  · exact h.higher _
  · exact Exact.zero.closed

theorem Exact.sq (h : Exact u) (hb : Germ x u) (n i : ℕ) : Exact (AS.sq n i u) := by
  unfold AS.sq; split
  · exact h.higher hb _
  · exact Exact.zero

theorem sq_value (hu : Closed u) (hv : Closed v) (h : value u = value v)
    (hb : Germ x (u-v)) (n i : ℕ) : value (sq n i u) = value (sq n i v) := by
  unfold sq; split
  · exact square_congr hu hv (eq_value.mp h) hb _
  · rfl

variable {D E : Based} {n m : ℕ}
attribute [local instance] based_nonempty

namespace Red

def square (u : Red D F₂ n) (i : ℕ) : Red D F₂ (n+i) :=
  ⟨sq n i u.co,sq_len u.dim i,u.closed.sq _ _,u.base.sq _ _⟩

theorem square_pre (f : E.Map D) (u : Red D F₂ n) (i : ℕ) :
    pull f.f (u.square i).co = ((pre f u).square i).co :=
  sq_pull _ _ _ _

theorem square_zero (u : Red D F₂ n) : (u.square 0).co = u.co := sq_zero u.dim
theorem square_top (u : Red D F₂ n) : (u.square n).co = cup u.co u.co := sq_top _ _

theorem square_congr (u v : Red D F₂ n) (h : value u.co = value v.co) (i : ℕ) :
    value (u.square i).co = value (v.square i).co :=
  sq_value u.closed v.closed h (u.base.sub v.base) _ _

theorem square_exact (u : Red D F₂ n) (h : Exact u.co) (i : ℕ) : Exact (u.square i).co :=
  h.sq u.base _ _

theorem square_pull_exact (u : Red D F₂ n) (f : E.Map D) (h : Exact (pull f.f u.co))
    (i : ℕ) : Exact (pull f.f (u.square i).co) := by
  rw [square_pre]; exact (pre f u).square_exact h _

theorem square_add (u v : Red D F₂ n) (i : ℕ) :
    value ((u.diff v).square i).co = value (u.square i).co + value (v.square i).co := by
  change value (sq n i (u.co-v.co)) = value (sq n i u.co) + value (sq n i v.co)
  rw [sub_two]; unfold sq; split
  · exact AS.square_add u.closed v.closed _
  · simp

end Red
end Barratt.AS

end

/-! Stability of the squares. The primitive on the cylinder is
chosen with the given cup product on its top face and zero on the
other faces. -/
noncomputable section
namespace Barratt.AS
open Filter Set Topology
open scoped unitInterval

variable {X : Type} {u v : Co X F₂}

theorem sq_primitive (n i : ℕ) (hi : i ≤ n+1) (hu : u [] = 0) :
    sq (n+1) i (d u) =
      d (higher (n+1-i) u (d u) + sq n i u) := by
  rw [sq,if_pos hi,d_add,sq]
  by_cases he : i ≤ n
  · rw [if_pos he,show n+1-i = (n-i)+1 by omega,d_higher,d_d,higher_right_zero,
      add_zero,d_square _ _ hu]
    funext l; simp only [Pi.add_apply]; grind
  · rw [if_neg he,show n+1-i = 0 by omega,d_low _ _ hu rfl,d_d,higher_right_zero,
      d_zero,add_zero,add_zero]

variable [TopologicalSpace X] {x : X}

theorem Germ.higher_congr (hu : Germ x (u-v)) (i : ℕ) :
    Germ x (higher i u u - higher i v v) := by
  have a := hu.higher_left u i
  have b := hu.higher_right v i
  rw [sub_two,higher_add,← sub_two] at a
  rw [sub_two,higher_right_add,← sub_two] at b
  simpa only [sub_add_sub_cancel] using a.add b

theorem Germ.sq_congr (hu : Germ x (u-v)) (n i : ℕ) :
    Germ x (AS.sq n i u - AS.sq n i v) := by
  unfold AS.sq; split
  · exact hu.higher_congr _
  · rw [sub_zero]; exact Germ.zero

theorem Null.sq_congr (hu : Null (u-v)) (n i : ℕ) :
    Null (AS.sq n i u - AS.sq n i v) := fun x => (hu x).sq_congr _ _

def sqRamp (n i : ℕ) (u : Co X F₂) :=
  higher (n+1-i) (ramp u) (rise u) + (sq n i (ramp u) - ramp (sq n i u))

omit [TopologicalSpace X] in
theorem sqRamp_d (n i : ℕ) (hi : i ≤ n+1) (hu : u [] = 0) :
    d (sqRamp n i u) = sq (n+1) i (rise u) - rise (sq n i u) := by
  rw [sqRamp,← add_sub_assoc,d_sub,rise,← sq_primitive n i hi ((ramp_nil u).trans hu)]
  rfl

theorem sqRamp_end (n i : ℕ) (h : Closed u) (hu : u [] = 0) (t : I)
    (ht : t = 0 ∨ t = 1) (x : X) : Germ (t,x) (sqRamp n i u) := by
  apply ((rise_end h x t ht).higher_right _ _).add
  rcases ht with rfl|rfl
  · have h₀ : (upper X)ᶜ ∈ 𝓝 ((0:I),x) := by
      apply mem_of_superset ((isOpen_lt
        (show Continuous (fun p : I × X => (p.1:ℝ)) by fun_prop)
        (continuous_const (y := (1/2:ℝ)))).mem_nhds (by norm_num))
      exact fun p hp => not_lt_of_ge (le_of_lt (show (p.1:ℝ) < 1/2 from hp))
    have hz : sq n i u [] = 0 := by unfold sq; split <;> simp
    exact ((gate_outside h₀ (u := pull Prod.snd u) hu).sq n i).sub
      (gate_outside h₀ (u := pull Prod.snd (sq n i u)) hz)
  · have h₁ : upper X ∈ 𝓝 ((1:I),x) :=
      (isOpen_lt continuous_const
        (show Continuous (fun p : I × X => (p.1:ℝ)) by fun_prop)).mem_nhds (by norm_num)
    have a := (gate_inside h₁ (pull Prod.snd u)).sq_congr n i
    have b := gate_inside h₁ (pull Prod.snd (sq n i u))
    rw [sq_pull] at b
    have e := a.sub b
    rw [sub_sub_sub_cancel_right,← sq_pull] at e
    exact e

variable {D : Based} [CompactSpace D.carrier] [T2Space D.carrier] {n : ℕ}
attribute [local instance] Based.sus_compact Based.sus_t2 Based.susp_compact Based.susp_t2

theorem Red.sq_sus (u : Red D F₂ n) (i : ℕ) :
    value (u.sus.square i).co = value (u.square i).sus.co := by
  apply eq_value.mpr
  by_cases hi : i ≤ n+1
  case neg =>
    apply Null.exact
    apply (sus_collapse D).null_of_pull ((u.sus.square i).base.sub (u.square i).sus.base)
    rw [pull_sub]
    have e := (u.square i).sus_pull
    change Null (pull D.meridian _ - rise (sq n i u.co)) at e
    change Null (pull D.meridian (sq (n+1) i u.sus.co) - _)
    rw [sq_unstable (by omega : n+1 < i),pull_zero,zero_sub]
    rw [sq_unstable (by omega : n < i),rise,ramp_zero_co,d_zero,sub_zero] at e
    exact e.neg
  apply (sus_collapse D).exact_of_pull ((u.sus.square i).base.sub (u.square i).sus.base)
    (w := sqRamp n i u.co)
  · rw [pull_sub]
    change Null (pull D.meridian (sq (n+1) i u.sus.co) - _ - _)
    rw [sq_pull]
    have h := (u.sus_pull.sq_congr (n+1) i).minus (u.square i).sus_pull
    rw [sqRamp_d _ _ hi u.base.nil]
    exact h
  · rintro ⟨t,x⟩ h
    rcases (D.meridian_eq_base_iff t x).mp h with h|h|h
    · exact sqRamp_end _ _ u.closed u.base.nil t (.inl h) x
    · exact sqRamp_end _ _ u.closed u.base.nil t (.inr h) x
    · subst x
      exact ((rise_side u.base t).higher_right _ _).add
        (((u.base.ramp t).sq _ _).sub ((u.base.sq _ _).ramp t))

end Barratt.AS

end
