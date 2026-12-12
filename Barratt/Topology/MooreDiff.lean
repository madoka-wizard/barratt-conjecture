import Barratt.AS.Integral

/-! The integral lower cochain on the cone. The correction at height
one half multiplies the pullback of the upper generator by four. -/
noncomputable section
namespace Barratt.AS.Moore
open Filter Set Topology Cone
open scoped unitInterval
attribute [local instance] circle_compact circle_t2

variable {R : Type} [Ring R]
abbrev K := Quot J
def polar (x : K) : I × S1.carrier := (height data x,Cone.angular data x)

theorem polar_pinch : pinchMoore.f ∘ reduce = S1.meridian ∘ polar := by
  funext x
  induction x using Quot.inductionOn with | _ p =>
  rcases p with z|⟨t,z⟩
  · exact (S1.meridian_base 0 _ (.inl rfl)).symm
  · change S1.meridian (t,z) = S1.meridian (t,Cone.angular data (top J (t,z)))
    by_cases h : t = 0
    · exact (S1.meridian_base _ _ (.inl h)).trans (S1.meridian_base _ _ (.inl h)).symm
    by_cases k : t = 1
    · exact (S1.meridian_base _ _ (.inr (.inl k))).trans
        (S1.meridian_base _ _ (.inr (.inl k))).symm
    rw [angular_top data h k]

theorem polar_cont {x : K} (h : height data x ≠ 0) (k : height data x ≠ 1) :
    ContinuousAt polar x :=
  (height data).continuous.continuousAt.prodMk_nhds (angular_cont data h k)

def mid := {x : K | 1/2 < (height data x : ℝ)}
theorem mid_open : IsOpen mid := isOpen_lt continuous_const (height_cont _)

variable (i : Red S1 R 1) (w : Co S1.carrier R)

def step := gate mid (pull (Cone.angular data) i.co)
def upper := pull reduce (pull pinchMoore.f i.sus.co)
def adjust := adjusted data i w - 4 • step i
def lift := gate (main data) (adjust i w)

theorem step_low {x : K} (h : height data x = 0) : Germ x (step i) := by
  apply gate_outside (u := pull (Cone.angular data) i.co) _ i.base.nil
  have hh : (height data x : ℝ) < 1/2 := by rw [h]; norm_num
  apply mem_of_superset ((isOpen_lt (height_cont data) continuous_const).mem_nhds hh)
  exact fun y hy => not_lt_of_ge (le_of_lt (show (height data y:ℝ) < 1/2 from hy))

theorem step_diff {x : K} (h : height data x ≠ 1) : Germ x (d (step i) - upper i) := by
  by_cases hn : height data x = 0
  · have hb : pinchMoore.f (reduce x) = S1.sus.pt := by
      change (pinchMoore.f ∘ reduce) x = _
      rw [polar_pinch]
      exact S1.meridian_base _ _ (.inl hn)
    have hu : Germ x (upper i) := by
      rw [upper,pull_pull]
      exact Germ.pull (f := pinchMoore.f ∘ reduce)
        (by rw [Function.comp_apply,hb]; exact i.sus.base)
        (pinchMoore.f.continuous.comp reduce.continuous).continuousAt
    exact (step_low i hn).d.sub hu
  · have he := Germ.pull (f := polar) (i.sus_pull _) (polar_cont hn h)
    rw [pull_sub,pull_pull,rise,← d_pull,ramp,gate_pull,pull_pull] at he
    rw [upper,pull_pull,polar_pinch]
    have hh := he.neg
    rw [neg_sub] at hh
    exact hh

theorem neutral {x : K} (he : Null (pull fourCircle.f i.co - 4 • i.co - d w))
    (h : x ∈ mid) (ht : height data x ≠ 1) : Germ x (adjust i w) := by
  have hn : height data x ≠ 0 := by
    change 1/2 < (height data x : ℝ) at h
    intro e; rw [e] at h; norm_num at h
  have hb : x ∈ band data := by
    change 1/2 < (height data x : ℝ) at h
    change 1/3 < (height data x : ℝ)
    linarith
  have eq : retract data =ᶠ[𝓝 x] fourCircle.f ∘ Cone.angular data := by
    filter_upwards [(isOpen_ne_fun (height data).continuous (continuous_const (y := (0:I)))).mem_nhds hn,
      (isOpen_ne_fun (height data).continuous (continuous_const (y := (1:I)))).mem_nhds ht]
      with z h₁ h₂
    exact agreement data z h₁ h₂
  have e := Germ.pull (f := Cone.angular data) (he _) (angular_cont data hn ht)
  rw [pull_sub,pull_sub,pull_pull,pull_nsmul,← d_pull] at e
  have a := (Germ.same eq i.co).add e
  have b := (gate_inside ((band_open data).mem_nhds hb) (pull (Cone.angular data) w)).d
  have c := (gate_inside (mid_open.mem_nhds h) (pull (Cone.angular data) i.co)).nsmul 4
  rw [d_sub] at b
  rw [smul_sub] at c
  have z := (a.sub b).sub c
  unfold adjust adjusted step
  convert z using 1
  abel

theorem lift_len (hw : Len 1 w) : Len 2 (lift i w) :=
  gate_len (((i.dim.pull _).sub (gate_len (hw.pull _) _).d).sub
    ((gate_len (i.dim.pull _) _).nsmul _)) _

theorem lift_nil : adjust i w [] = 0 := by
  have a : adjusted data i w [] = 0 := by
    change i.co [] - 0 = 0
    rw [i.base.nil,sub_zero]
  have b : step i [] = 0 := (gate_nil _ _).trans i.base.nil
  simp [adjust,a,b]

theorem lift_off_tip (he : Null (pull fourCircle.f i.co - 4 • i.co - d w)) {x : K}
    (ht : height data x ≠ 1) : Germ x (lift i w - adjust i w) := by
  by_cases hm : x ∈ main data
  · exact gate_inside ((main_open data).mem_nhds hm) _
  have hx : x ∈ mid := by
    change ¬ (height data x : ℝ) < 2/3 at hm
    change 1/2 < (height data x : ℝ)
    linarith
  have h := neutral i w he hx ht
  exact (h.gate _).sub h

end Barratt.AS.Moore

end

/-! The integral coboundary on the reduced Moore space. -/
noncomputable section
namespace Barratt.AS

open Filter Set Topology Cone
open scoped unitInterval
attribute [local instance] circle_compact circle_t2 Moore2_compact Moore2_t2

variable {R : Type} [Ring R]

theorem pull_add {X Y : Type} (f : X → Y) (u v : Co Y R) :
    pull f (u+v) = pull f u + pull f v := rfl

theorem gate_sub {X : Type} (S : Set X) (u v : Co X R) :
    gate S (u-v) = gate S u - gate S v := by
  funext l; simp only [gate,Pi.sub_apply]; split <;> simp

namespace Moore
variable (i : Red S1 R 1) (w : Co S1.carrier R)

theorem lift_eq : lift i w = extend data i w - 4 • gate (main data) (step i) := by
  rw [lift,adjust,gate_sub,gate_nsmul]; rfl

theorem lift_tip {x : K} (h : height data x = 1) : Germ x (lift i w) := by
  apply gate_outside _ (lift_nil i w)
  have hh : 2/3 < (height data x : ℝ) := by rw [h]; norm_num
  apply mem_of_superset ((isOpen_lt continuous_const (height_cont data)).mem_nhds hh)
  exact fun y hy => not_lt_of_ge (le_of_lt (show 2/3 < (height data y:ℝ) from hy))

theorem polar_base {x : K} (h : height data x = 1) :
    pinchMoore.f (reduce x) = S1.sus.pt := by
  change (pinchMoore.f ∘ reduce) x = _
  rw [polar_pinch]
  exact S1.meridian_base _ _ (.inr (.inl h))

theorem lift_supported (hw : Germ S1.pt w) (x : K) (h : reduce x = Moore2.pt) :
    Germ x (lift i w) := by
  by_cases ht : height data x = 1
  · exact lift_tip i w ht
  have he : Germ x (step i) := by
    by_cases hz : height data x = 0
    · exact step_low i hz
    have e : S1.meridian (polar x) = S1.sus.pt := by
      change (S1.meridian ∘ polar) x = _
      rw [← polar_pinch,Function.comp_apply,h,pinchMoore.base]
    have ha := ((S1.meridian_eq_base_iff (height data x) (Cone.angular data x)).mp e)
    have h₀ := (ha.resolve_left hz).resolve_left ht
    exact (Germ.pull (f := Cone.angular data) (by rw [h₀]; exact i.base)
      (angular_cont data hz ht)).gate _
  rw [lift_eq]
  exact (supported i hw x h).sub ((he.gate _).nsmul 4)

theorem lift_lower (hw : Germ S1.pt w) :
    Null (pull (lower J) (lift i w) - i.co) := by
  rw [lift_eq,pull_sub,extend_lower data i w hw.nil,sub_sub_cancel_left,pull_nsmul]
  apply Null.neg
  apply Null.nsmul
  intro x
  exact (Germ.gate (step_low i (x := lower J x) rfl) _).pull (lower J).continuous.continuousAt

theorem lift_d (he : Null (pull fourCircle.f i.co - 4 • i.co - d w)) :
    Null (d (lift i w) + 4 • upper i) := by
  intro x
  by_cases ht : height data x = 1
  · have hb : Germ x (upper i) := by
      rw [upper,pull_pull]
      exact Germ.pull (f := pinchMoore.f ∘ reduce)
        (by rw [Function.comp_apply,polar_base ht]; exact i.sus.base)
        (pinchMoore.f.continuous.comp reduce.continuous).continuousAt
    exact (lift_tip i w ht).d.add (hb.nsmul _)
  have h := (lift_off_tip i w he ht).d
  have e := (step_diff i ht).nsmul 4
  have hr : Germ x (pull (retract data) (d i.co)) :=
    Germ.pull (i.closed _) (retract_cont data ht)
  rw [d_sub,adjust,d_sub,adjusted,d_sub,d_d,sub_zero,d_pull,d_nsmul] at h
  rw [smul_sub] at e
  convert (h.add hr).sub e using 1
  abel

theorem integral_lower (i : Red S1 R 1) :
    ∃ a : Co Moore2.carrier R, Len 2 a ∧ Germ Moore2.pt a ∧
      Null (pull bottom.f a - i.co) ∧ Null (d a + 4 • pull pinchMoore.f i.sus.co) := by
  obtain ⟨w,hwl,hw,he⟩ := circle_primitive i
  have hl := lift_len i w hwl
  letI : CompactSpace K := Quot.compactSpace
  obtain ⟨a,ha,hm⟩ := collapse.descent (lift_supported i w hw)
  have hp : Null (pull reduce (part 2 a) - lift i w) := by
    have k := hm.part 2
    have eq : part 2 (pull reduce a) = pull reduce (part 2 a) := by
      funext l; simp [part]
    rwa [part_sub,hl.part,eq] at k
  refine ⟨part 2 a,part_len _ _,ha.part _,?_,?_⟩
  · have e := hp.pull (lower (L := S1) (K := S1) J).continuous
    rw [pull_sub,pull_pull] at e
    exact e.chain (lift_lower i w hw)
  · apply collapse.null_of_pull ((ha.part 2).d.add ((Red.pre pinchMoore i.sus).base.nsmul _))
    rw [pull_add,pull_nsmul,← d_pull]
    have e := hp.d
    rw [d_sub] at e
    have h := e.add (lift_d i w he)
    rwa [← add_assoc,sub_add_cancel] at h

end Moore
end Barratt.AS

end
