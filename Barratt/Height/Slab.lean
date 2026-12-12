import Barratt.Height.View

/-! Extend the lower word through the overlap using the first
cancellation. At the top of the overlap it reads as the upper word
followed by the inverse of the transition. -/
noncomputable section
namespace Barratt.Height

open Reduced Set
open scoped unitInterval

variable {A : Based} {T : Type} [TopologicalSpace T] {c : PointCollar A}
    {f : C(T,A.sus.carrier)}

def up : C(ℝ,I) := ⟨fun q => clip (20*q-10),by fun_prop⟩
def across : C(ℝ,I) := ⟨fun q => clip (20*q-11),by fun_prop⟩
def down : C(ℝ,I) := ⟨fun q => clip (17-20*q),by fun_prop⟩
def follow : C(ℝ,I) := ⟨fun q => clip (16-20*q),by fun_prop⟩

theorem up_zero : up (1/2) = 0 := clip_lo (by norm_num)
theorem up_one : up (11/20) = 1 := clip_hi (by norm_num)
theorem across_zero : across (11/20) = 0 := clip_lo (by norm_num)
theorem across_one : across (3/5) = 1 := clip_hi (by norm_num)
theorem down_one {r : ℝ} (h : r ≤ 4/5) : down r = 1 := clip_hi (by linarith)
theorem down_zero : down (17/20) = 0 := clip_lo (by norm_num)
theorem follow_zero : follow (4/5) = 0 := clip_lo (by norm_num)
theorem follow_one {r : ℝ} (h : r ≤ 3/4) : follow r = 1 := clip_hi (by linarith)

namespace Sheet
variable (s : Sheet c f) (C : Coherence A)

def extend (x : T) : (J A).carrier :=
  if height c f x ≤ 1/2 then s.a x
  else if height c f x ≤ 11/20 then s.a x * C.rise (up (height c f x),key c f x)
  else s.b x * C.inv (key c f x)

theorem extend_old {x : T} (h : height c f x ≤ 1/2) : s.extend C x = s.a x :=
  if_pos h

theorem extend_new {x : T} (h : 11/20 ≤ height c f x) :
    s.extend C x = s.b x * C.inv (key c f x) := by
  rw [extend,if_neg (by linarith : ¬ height c f x ≤ 1/2)]
  split
  · have e : height c f x = 11/20 := by linarith
    rw [e,up_one,C.rise_one,s.meet x (by linarith) (by linarith),mul_assoc]
  · rfl

variable [LocallyCompactSpace T] [CompactSpace A.carrier] [T2Space A.carrier]

theorem extend_cont : ContinuousOn (s.extend C) {x | height c f x ≤ 4/5} := by
  let q := height c f
  have hc : IsClosed {x | q x ≤ 4/5} := isClosed_le q.continuous continuous_const
  have ha : IsClosed ({x | q x ≤ 4/5} ∩ {x | 1/2 ≤ q x}) :=
    hc.inter (isClosed_le continuous_const q.continuous)
  unfold extend
  refine piece hc q (1/2) (s.ha.mono (fun _ hx =>
    le_trans hx.2 (by norm_num : (1:ℝ)/2 ≤ 3/5))) ?_ ?_
  · refine piece ha q (11/20) ?_ ?_ ?_
    · refine mul_on (ha.inter (isClosed_le q.continuous continuous_const))
        (s.ha.mono (fun _ hx => le_trans hx.2 (by norm_num : (11:ℝ)/20 ≤ 3/5))) ?_
      refine C.rise.continuous.comp_continuousOn
        ((up.continuous.comp q.continuous).continuousOn.prodMk ?_)
      exact key_cont c f continuousOn_id (fun _ hx =>
        ⟨lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hx.1.2,
          lt_of_le_of_lt hx.2 (by norm_num : (11:ℝ)/20 < 1)⟩)
    · refine mul_on (ha.inter (isClosed_le continuous_const q.continuous))
        (s.hb.mono (fun _ hx => le_trans (by norm_num : (2:ℝ)/5 ≤ 1/2) hx.1.2)) ?_
      exact C.inv.continuous.comp_continuousOn (key_cont c f continuousOn_id (fun _ hx =>
        ⟨lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hx.1.2,
          lt_of_le_of_lt hx.1.1 (by norm_num : (4:ℝ)/5 < 1)⟩))
    · intro x _ hx
      change height c f x = 11/20 at hx
      rw [hx,up_one,C.rise_one,s.meet x (by linarith) (by linarith),mul_assoc]
  · intro x _ hx
    change height c f x = 1/2 at hx
    rw [hx,if_pos (by norm_num : (1:ℝ)/2 ≤ 11/20),up_zero,C.rise_zero,mul_one]

end Sheet

end Barratt.Height

end

/-! The three pieces of the deformation of the upper word. The
middle piece is the coherence square at the overlap of the two
cancellations. -/
noncomputable section
namespace Barratt.Height

open Reduced Set
open scoped unitInterval

variable {A : Based} {T : Type} [TopologicalSpace T] {c : PointCollar A}
    {f : C(T,A.sus.carrier)} (s : Sheet c f) (C : Coherence A)

namespace Sheet

def band1 (z : I × T) :=
  s.a z.2 * (C.rise (z.1 * up (height c f z.2),key c f z.2) * token c f z.2)

def band2 (z : I × T) :=
  s.a z.2 * C.square (across (height c f z.2),z.1,key c f z.2)

def band3 (z : I × T) :=
  s.b z.2 * C.fall (z.1 * down (height c f z.2),key c f z.2)

def change (z : I × T) :=
  if height c f z.2 ≤ 11/20 then s.band1 C z
  else if height c f z.2 ≤ 3/5 then s.band2 C z
  else if height c f z.2 ≤ 17/20 then s.band3 C z else s.b z.2

theorem join12 (z : I × T) (h : height c f z.2 = 11/20) : s.band1 C z = s.band2 C z := by
  rw [band1,band2,h,up_one,mul_one,across_zero,C.sq_left]

theorem join23 (z : I × T) (h : height c f z.2 = 3/5) : s.band2 C z = s.band3 C z := by
  rw [band2,band3,h,across_one,C.sq_right,down_one (by norm_num),mul_one,
    s.meet z.2 (by linarith) h.le,mul_assoc]

theorem join34 (z : I × T) (h : height c f z.2 = 17/20) : s.band3 C z = s.b z.2 := by
  rw [band3,h,down_zero,mul_zero,C.fall_zero,mul_one]

theorem change_meet (t : I) (x : T) (h : height c f x = 1/2) :
    s.change C (t,x) = s.a x * token c f x := by
  simp only [change,h,if_pos (show (1:ℝ)/2 ≤ 11/20 by norm_num),band1,up_zero,mul_zero,
    C.rise_zero,one_mul]

theorem change_start (x : T) (h : 1/2 ≤ height c f x) : s.change C (0,x) = s.b x := by
  simp only [change,band1,band2,band3,zero_mul,C.rise_zero,C.sq_zero,C.fall_zero,one_mul,mul_one]
  split
  · exact (s.meet x (by linarith) (by linarith)).symm
  split
  · exact (s.meet x (by linarith) (by linarith)).symm
  · simp

theorem change_end (x : T) (l : 1/2 ≤ height c f x) (h : height c f x ≤ 4/5) :
    s.change C (1,x) = s.extend C x * token c f x := by
  rcases l.eq_or_lt with e|e
  · rw [change_meet _ _ _ _ e.symm,extend_old _ _ e.ge]
  simp only [change]
  split
  · rename_i h'
    simp only [band1,one_mul,extend,if_neg e.not_ge,if_pos h',mul_assoc]
  rw [s.extend_new C (by linarith)]
  split
  · simp only [band2,C.sq_one]
    rw [s.meet x (by linarith) (by linarith),mul_assoc,mul_assoc]
  · rw [if_pos (by linarith : height c f x ≤ 17/20)]
    simp only [band3,one_mul,down_one h,C.fall_one,mul_assoc]

end Sheet

end Barratt.Height

end

/-! Continuity of the adjusted upper chart and its compatibility on
the seam, while the point of the suspension remains fixed. -/
noncomputable section
namespace Barratt.Height

open Reduced Set
open scoped unitInterval

namespace Sheet
variable {A : Based} {T : Type} [TopologicalSpace T] {c : PointCollar A}
    {f : C(T,A.sus.carrier)} (s : Sheet c f) (C : Coherence A)
    [LocallyCompactSpace T] [CompactSpace A.carrier] [T2Space A.carrier]

theorem change_cont :
    ContinuousOn (s.change C) {z : I × T | 1/2 ≤ height c f z.2} := by
  let q : C(I × T,ℝ) := ⟨fun z => height c f z.2,by fun_prop⟩
  let L : Set (I × T) := {z | 1/2 ≤ q z}
  let M := L ∩ {z | 11/20 ≤ q z}
  let N := M ∩ {z | 3/5 ≤ q z}
  have l : IsClosed L := isClosed_le continuous_const q.continuous
  have m : IsClosed M := l.inter (isClosed_le continuous_const q.continuous)
  have n : IsClosed N := m.inter (isClosed_le continuous_const q.continuous)
  have a {u : Set (I × T)} (h : ∀ z ∈ u, q z ≤ 3/5) :
      ContinuousOn (fun z => s.a z.2) u :=
    s.ha.comp continuous_snd.continuousOn (fun z hz => h z hz)
  have b {u : Set (I × T)} (h : ∀ z ∈ u, 1/2 ≤ q z) :
      ContinuousOn (fun z => s.b z.2) u :=
    s.hb.comp continuous_snd.continuousOn
      (fun z hz => le_trans (by norm_num : (2:ℝ)/5 ≤ 1/2) (h z hz))
  have k {u : Set (I × T)} (h : ∀ z ∈ u, 1/2 ≤ q z ∧ q z ≤ 17/20) :
      ContinuousOn (fun z => key c f z.2) u :=
    key_cont c f continuous_snd.continuousOn (fun z hz =>
      ⟨lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (h z hz).1,
        lt_of_le_of_lt (h z hz).2 (by norm_num : (17:ℝ)/20 < 1)⟩)
  unfold change
  refine piece l q (11/20) ?_ (piece m q (3/5) ?_ (piece n q (17/20) ?_ ?_ ?_) ?_) ?_
  · have hc : IsClosed (L ∩ {z | q z ≤ 11/20}) := l.inter (isClosed_le q.continuous continuous_const)
    have h := k (u := L ∩ {z | q z ≤ 11/20}) (fun z hz => ⟨hz.1,
      le_trans hz.2 (by norm_num : (11:ℝ)/20 ≤ 17/20)⟩)
    exact mul_on hc (a (fun _ hz => le_trans hz.2 (by norm_num : (11:ℝ)/20 ≤ 3/5)))
      (mul_on hc (C.rise.continuous.comp_continuousOn
        ((continuous_fst.mul (up.continuous.comp q.continuous)).continuousOn.prodMk h))
        ((single A).continuous.comp_continuousOn h))
  · have hc : IsClosed (M ∩ {z | q z ≤ 3/5}) := m.inter (isClosed_le q.continuous continuous_const)
    exact mul_on hc (a (fun _ hz => hz.2)) (C.square.continuous.comp_continuousOn
      ((across.continuous.comp q.continuous).continuousOn.prodMk
        (continuous_fst.continuousOn.prodMk (k (fun _ hz => ⟨hz.1.1,
          le_trans hz.2 (by norm_num : (3:ℝ)/5 ≤ 17/20)⟩)))))
  · have hc : IsClosed (N ∩ {z | q z ≤ 17/20}) :=
      n.inter (isClosed_le q.continuous continuous_const)
    exact mul_on hc (b (fun _ hz => hz.1.1.1)) (C.fall.continuous.comp_continuousOn
      ((continuous_fst.mul (down.continuous.comp q.continuous)).continuousOn.prodMk
        (k (fun _ hz => ⟨hz.1.1.1,hz.2⟩))))
  · exact b (fun _ hz => hz.1.1.1)
  · exact fun z _ hz => s.join34 C z hz
  · intro z _ hz
    change height c f z.2 = 3/5 at hz
    rw [if_pos (le_trans hz.le (by norm_num : (3:ℝ)/5 ≤ 17/20))]
    exact s.join23 C z hz
  · intro z _ hz
    change height c f z.2 = 11/20 at hz
    rw [if_pos (le_trans hz.le (by norm_num : (11:ℝ)/20 ≤ 3/5))]
    exact s.join12 C z hz

def adjust : View c (show C(I × T,A.sus.carrier) from ⟨fun z => f z.2,by fun_prop⟩) where
  a z := s.a z.2
  b := s.change C
  ha := s.view.ha.comp continuous_snd.continuousOn (fun _ h => h)
  hb := s.change_cont C
  meet z h := s.change_meet C z.1 z.2 h

end Sheet

end Barratt.Height

end

/-! Transport of the two words across a short segment of the path.
The time at which we sample a transition letter is tapered to zero
at the outer edge of the enlarged overlap. -/
noncomputable section
namespace Barratt.Height

open Reduced Set
open scoped unitInterval

variable {A : Based} {T : Type} [TopologicalSpace T] {c : PointCollar A}
    {f : C(T,A.sus.carrier)} {g : C(I × T,A.sus.carrier)}

structure Small (c : PointCollar A) (f : C(T,A.sus.carrier)) (g : C(I × T,A.sus.carrier)) : Prop where
  start : ∀ x, g (0,x) = f x
  near : ∀ t x, |height c g (t,x) - height c f x| < 1/20

def delay (c : PointCollar A) (f : C(T,A.sus.carrier)) : C(I × T,I × T) :=
  ⟨fun z => (z.1 * follow (height c f z.2),z.2),by fun_prop⟩

theorem delay_start (x : T) : delay c f (0,x) = (0,x) := by simp [delay]

theorem delay_fixed (z : I × T) (h : height c f z.2 ≤ 3/4) : delay c f z = z := by
  simp [delay,follow_one h]

theorem delay_stop (z : I × T) (h : height c f z.2 = 4/5) : delay c f z = (0,z.2) := by
  simp [delay,h,follow_zero]

theorem Small.lo (d : Small c f g) (z : I × T) (h : height c g z ≤ 3/5) :
    height c f z.2 ≤ 3/4 := by
  obtain ⟨a,b⟩ := abs_lt.mp (d.near z.1 z.2)
  linarith

theorem Small.hi (d : Small c f g) (z : I × T) (h : 2/5 ≤ height c g z) :
    1/3 ≤ height c f z.2 := by
  obtain ⟨a,b⟩ := abs_lt.mp (d.near z.1 z.2)
  linarith

variable (s : Sheet c f) (C : Coherence A)

def Sheet.advance (g : C(I × T,A.sus.carrier)) (z : I × T) :=
  if height c f z.2 ≤ 4/5 then s.extend C z.2 * token c g (delay c f z)
  else s.change C (1,z.2)

theorem Sheet.advance_start (d : Small c f g) (x : T) (h : 1/2 ≤ height c f x) :
    s.advance C g (0,x) = s.change C (1,x) := by
  simp only [advance,delay_start,token,key,d.start]
  split
  · exact (s.change_end C x h ‹_›).symm
  · rfl

variable [LocallyCompactSpace T] [CompactSpace A.carrier] [T2Space A.carrier]

theorem Sheet.advance_cont (d : Small c f g) :
    ContinuousOn (s.advance C g) {z | 2/5 ≤ height c g z} := by
  let q : C(I × T,ℝ) := ⟨fun z => height c f z.2,by fun_prop⟩
  have hc : IsClosed {z | 2/5 ≤ height c g z} :=
    isClosed_le continuous_const (height c g).continuous
  unfold advance
  refine piece hc q (4/5) ?_ ?_ ?_
  · refine mul_on (hc.inter (isClosed_le q.continuous continuous_const))
      ((s.extend_cont C).comp continuous_snd.continuousOn (fun _ hz => hz.2)) ?_
    apply (single A).continuous.comp_continuousOn
    apply key_cont c g (delay c f).continuous.continuousOn
    intro z hz
    have hl := d.hi z hz.1
    have hu : height c f z.2 ≤ 4/5 := hz.2
    have hh := abs_lt.mp (d.near (delay c f z).1 z.2)
    change - ((1:ℝ)/20) < height c g (delay c f z) - height c f z.2 ∧
      height c g (delay c f z) - height c f z.2 < 1/20 at hh
    constructor <;> linarith
  · refine (s.change_cont C).comp (show Continuous (fun z : I × T => ((1:I),z.2))
      by fun_prop).continuousOn ?_
    exact fun _ hz => le_trans (by norm_num : (1:ℝ)/2 ≤ 4/5) hz.2
  · intro z _ h
    change height c f z.2 = 4/5 at h
    rw [delay_stop _ h]
    simp only [token,key,d.start]
    exact (s.change_end C _ (by linarith) h.le).symm

def Sheet.slab (d : Small c f g) : Sheet c g where
  a z := s.extend C z.2
  b := s.advance C g
  ha := (s.extend_cont C).comp continuous_snd.continuousOn (fun z hz =>
    le_trans (d.lo z hz) (by norm_num : (3:ℝ)/4 ≤ 4/5))
  hb := s.advance_cont C d
  meet z _ hz := by
    have h := d.lo z hz
    rw [Sheet.advance,if_pos (le_trans h (by norm_num : (3:ℝ)/4 ≤ 4/5)),delay_fixed z h]

def Sheet.cut (s : Sheet c g) (t : I) : Sheet c (g.curry t) where
  a x := s.a (t,x)
  b x := s.b (t,x)
  ha := s.ha.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => h)
  hb := s.hb.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => h)
  meet x := s.meet (t,x)

end Barratt.Height

end
