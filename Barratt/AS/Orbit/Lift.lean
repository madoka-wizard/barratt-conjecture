import Barratt.AS.Reduction

/-! On the last projective axis the other two upper products
vanish. The last one is nonzero by injectivity of the quotient
map in degree 102 and the order-four integral orientation. -/
noncomputable section
namespace Barratt.AS.Orbit
open UpperSlot
attribute [local instance] Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2 circle_compact circle_t2 four_compact four_t2
  HP2_compact HP2_t2 Moore2_compact Moore2_t2 upper_compact upper_t2 rest_compact rest_t2
  space_compact space_t2 Y_compact Y_t2 top_compact top_t2 based_nonempty

open Based Red

def axisMap : Axis.Map Space :=
  tensorMap (tensorMap (tensorMap (copy Rest) CellMap.low) CellMap.low) (copy HP2)

def test : (Axis.susp 4).Map Target := suspMap axisMap 4

theorem reflect_susp {D : Based} [CompactSpace D.carrier] [T2Space D.carrier]
    {R : Type} [Ring R] {n : ℕ} (u : Red D R n) (k : ℕ)
    (e : Exact (u.susp k).co) : Exact u.co := by
  induction k with
  | zero => exact e
  | succ k ih => exact ih ((u.susp k).trace.reflects e)

namespace Data
variable (s : Data F₂)

def lower := Red.pre CellMap.low s.h

theorem restrict {n m k : ℕ} (a : Red HP2 F₂ n) (b : Red HP2 F₂ m) (c : Red HP2 F₂ k) :
    Carries test ((((s.r.smash (Red.pre CellMap.low a)).smash
      (Red.pre CellMap.low b)).smash c).susp 4) (s.triple a b c) :=
  ((((Carries.self s.r).smash (Carries.pre _ a)).smash (Carries.pre _ b)).smash
    (Carries.self c)).susp 4

theorem low_top : value (Red.pre CellMap.low s.t).co = 0 := by
  change value (pull CellMap.low.f (pull p.f s.z.co)) = _
  rw [pull_pull,show (p.f ∘ CellMap.low.f) = fun _ => U.pt from funext p_lower]
  exact zero_value.mpr (s.z.closed.constant U.pt)

theorem test_left : back test.f (value s.left.co) = 0 := by
  exact (s.restrict s.t s.h s.h).back_eq.trans (susp_zero_value _
    (smash_zero_l _ _ (smash_zero_l _ _ (smash_zero_r _ _ s.low_top))) 4)

theorem test_middle : back test.f (value s.middle.co) = 0 := by
  exact (s.restrict s.h s.t s.h).back_eq.trans (susp_zero_value _
    (smash_zero_l _ _ (smash_zero_r _ _ s.low_top)) 4)

def faceWord : Red Face F₂ 94 := (s.r.smash s.lower).smash s.lower

theorem test_right (h : ¬ Exact (s.faceWord.smash s.z).co) :
    back test.f (value s.right.co) ≠ 0 := by
  intro e
  have t := (s.restrict s.h s.h s.t).back_eq.symm.trans e
  have u : Exact (s.faceWord.smash s.t).co :=
    reflect_susp _ 4 (zero_value.mp t)
  apply h
  apply (plane_pair.smash Face).inject _ face_zero
  have k := Red.smash_restrict (copy Face) p (smashLeft Face p) (fun _ _ => rfl)
    s.faceWord s.z
  rw [Red.pre_copy] at k
  exact k.exact.iff_of_sub.mpr u

end Data

end Barratt.AS.Orbit

end

/-! Cartan on the three projective factors. Reduction of the cyclic
sum is the fourth square of a class with trivial lower squares. -/
noncomputable section
namespace Barratt.AS.Orbit
open UpperSlot
attribute [local instance] Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2 circle_compact circle_t2 four_compact four_t2
  HP2_compact HP2_t2 Moore2_compact Moore2_t2 upper_compact upper_t2 rest_compact rest_t2
  space_compact space_t2 Y_compact Y_t2 top_compact top_t2 based_nonempty

open Red
namespace Data

def reduced (s : Data (ZMod 4)) : Data F₂ :=
  ⟨change modTwo s.r,change modTwo s.h,change modTwo s.z⟩

theorem reduced_word (s : Data (ZMod 4)) {i j k : ℕ} (a : Red HP2 (ZMod 4) i)
    (b : Red HP2 (ZMod 4) j) (c : Red HP2 (ZMod 4) k) :
    Matches (s.triple a b c)
      (s.reduced.triple (change modTwo a) (change modTwo b) (change modTwo c)) :=
  ((((Matches.self s.r).smash (Matches.self a)).smash
    (Matches.self b)).smash (Matches.self c)).susp 4

theorem reduced_sum (s : Data (ZMod 4)) :
    value (coeff modTwo s.sum) = value s.reduced.sum := by
  have a : Matches s.left s.reduced.left := s.reduced_word s.t s.h s.h
  have b : Matches s.middle s.reduced.middle := s.reduced_word s.h s.t s.h
  have c : Matches s.right s.reduced.right := s.reduced_word s.h s.h s.t
  rw [sum,sum,coeff_add,coeff_add,map_add,map_add,map_add,map_add]
  exact congrArg₂ (· + ·) (Null.eq_value a)
    (congrArg₂ (· + ·) (Null.eq_value b) (Null.eq_value c))

variable (s : Data F₂)

def head := (s.r.smash s.h).smash s.h

theorem sq_head (hr : TrivialBelow s.r 5) (hh : SqFour s.h s.t) :
    value (s.head.square 4).co = value ((s.r.smash s.h).smash s.t).co -
      value ((s.r.smash s.t).smash s.h).co := by
  have e := hh.smash_r hr
  rw [head,e.1.coproduct hh.1,sub_value_two]
  exact congrArg₂ (· + ·) (smash_value_r _ _ _ hh.2) (smash_value_l _ _ _ e.2)

theorem sq_three (hr : TrivialBelow s.r 5) (hh : SqFour s.h s.t) :
    value ((s.word s.h s.h s.h).square 4).co =
      value ((s.word s.h s.h s.t).diff
        ((s.word s.h s.t s.h).diff (s.word (n := 8) (m := 4) (k := 4) s.t s.h s.h))).co := by
  have e := ((hh.smash_r hr).1.smash hh.1).coproduct hh.1
  have q := s.sq_head hr hh
  unfold head at q
  unfold word
  rw [e,smash_value_r _ _ _ hh.2,
    smash_sub_l _ s.h _ _ q]
  simp only [diff_co,sub_two,map_add,sub_value_two]

set_option maxHeartbeats 600000 in
theorem sq_sum (hr : TrivialBelow s.r 5) (hh : SqFour s.h s.t) :
    value (s.low.square 4).co = value s.sum := by
  let a := s.word s.h s.h s.t
  let b := s.word s.h s.t s.h
  let c := s.word (n := 8) (m := 4) (k := 4) s.t s.h s.h
  have e := (a.susp_diff (b.diff c) 4).chain
    ((Null.myself _).minus (b.susp_diff c 4))
  rw [low,triple,sq_susp,susp_value _ _ (s.sq_three hr hh) 4,e.eq_value,
    sub_two (a.susp 4).co,sub_two (b.susp 4).co]
  change value (s.right.co + (s.middle.co + s.left.co)) = _
  have g (a b c : Co Target.carrier F₂) : value (c + (b + a)) = value (a + (b + c)) := by
    rw [add_comm b a,add_comm c (a+b),add_assoc]
  exact g s.left.co s.middle.co s.right.co

theorem below (hr : TrivialBelow s.r 5) : TrivialBelow s.low 4 := by
  have h := plane_lower_squares s.h
  exact ((((hr.mono (by decide : 4 ≤ 5)).smash h).smash h).smash h).susp 4

end Data

theorem quiet_rest (l : Letters (ZMod 4)) : Quiet (ofLetters l).r := by
  have j : Quiet l.j := reduced_moore _
  have i : Quiet l.i := (reduced_moore l.j).pre bottom
  have z : Quiet l.p := last_squares _
  have b := i.susp 19
  exact (b.smash (j.susp 18)).smash (b.smash ((j.smash z).susp 18))

theorem geometric_line (l : Oriented (ZMod 4)) :
    SqFour (ofLetters l.geometric.toLetters).reduced.h
      (ofLetters l.geometric.toLetters).reduced.t := reduced_line _

end Barratt.AS.Orbit

end

/-! Independence and a complete description of the image of cyclic
summation after pullback. -/
noncomputable section
namespace Barratt.AS.Orbit
open UpperSlot
attribute [local instance] Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2 circle_compact circle_t2 four_compact four_t2
  HP2_compact HP2_t2 Moore2_compact Moore2_t2 upper_compact upper_t2 rest_compact rest_t2
  space_compact space_t2 Y_compact Y_t2 top_compact top_t2 based_nonempty

open Function

theorem Good.detect {s : Data (ZMod 4)} (h : Good s) :
    ¬ Exact (s.reduced.faceWord.smash s.reduced.z).co := by
  let a := Red.pre CellMap.low s.h
  let w := ((s.r.smash a).smash a).smash s.z
  have hc : Strong w.co :=
    Red.smash_strong _ _ (Red.smash_strong _ _ (Red.smash_strong _ _ h.rest h.line)
      h.line) h.top
  have hm : Matches w (s.reduced.faceWord.smash s.reduced.z) :=
    (((Matches.self s.r).smash (Matches.self a)).smash (Matches.self a)).smash
      (Matches.self s.z)
  intro e
  exact (by decide : ¬ 4 ∣ 2)
    (hc.divides w.base 2 (reduce_exact _ ((Null.exact hm).iff_of_sub.mpr e)))

theorem Good.basis {s : Data (ZMod 4)} (h : Good s) :
    Injective (Axes.form (value s.reduced.left.co) (value s.reduced.middle.co)
      (value s.reduced.right.co)) :=
  Axes.independent (back cycle.f) (back test.f)
    s.reduced.cycle_left s.reduced.cycle_middle s.reduced.cycle_right
    s.reduced.test_left s.reduced.test_middle (s.reduced.test_right h.detect)

variable {D : Based}

def total (R : Type) [Ring R] (f : D.Map Target) :
    Value Target.carrier R →+ Value D.carrier R :=
  let r : Value Target.carrier R →+ Value Target.carrier R := back cycle.f
  (back f.f).comp (AddMonoidHom.id _ + (r + r.comp r))

theorem total_apply {R : Type} [Ring R] (f : D.Map Target) (x : Value Target.carrier R) :
    total R f x = back f.f (x + (back cycle.f x + back cycle.f (back cycle.f x))) := rfl

theorem Good.total_zero {s : Data (ZMod 4)} (h : Good s) (f : D.Map Target)
    (e : back f.f (value s.reduced.sum) = 0) (u : Red Target F₂ 106) :
    total F₂ f (value u.co) = 0 := by
  apply Axes.vanish size _ _ _ h.basis _ _ _ _ u
  all_goals
    rw [total_apply,← e]
    simp only [s.reduced.cycle_left,s.reduced.cycle_middle,s.reduced.cycle_right,
      Data.sum,map_add] <;> abel

end Barratt.AS.Orbit

end

/-! The ambiguity in a lift is twice a binary class. Summing over
the three ordered projections kills this ambiguity after restriction
to the Moore source. The desired cyclic sum is itself invariant and
multiplication by three acts invertibly modulo four. -/
noncomputable section
namespace Barratt.AS.Orbit
open UpperSlot
attribute [local instance] Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2 circle_compact circle_t2 four_compact four_t2
  HP2_compact HP2_t2 Moore2_compact Moore2_t2 upper_compact upper_t2 rest_compact rest_t2
  space_compact space_t2 Y_compact Y_t2 top_compact top_t2 based_nonempty

open Based

variable {D : Based} (f : D.Map Target)

theorem double_total (t : Co Target.carrier F₂) (h : total F₂ f (value t) = 0) :
    total (ZMod 4) f (value (twiceBits t)) = 0 := by
  rw [total_apply,back_value,back_value,← map_add,← map_add,back_value] at h ⊢
  simp only [twice_pull,← twice_add]
  exact zero_value.mpr (zero_value.mp h).twiceBits

theorem triple_total {s : Data (ZMod 4)} (h : total (ZMod 4) f (value s.sum) = 0) :
    back f.f (value s.sum) = 0 := by
  have he : ∀ a : ZMod 4, 4 • a = 0 := by decide
  have z : 4 • back f.f (value s.sum) = 0 := by
    rw [back_value,← map_nsmul,show 4 • pull f.f s.sum = 0 from funext fun _ => he _,map_zero]
  rw [total_apply,s.cycle_sum,s.cycle_sum,map_add,map_add] at h
  have e : 3 • back f.f (value s.sum) = 0 := by
    rw [show (3:ℕ) = 1+2 by decide,add_smul,one_smul,two_smul]; exact h
  change (3+1 : ℕ) • back f.f (value s.sum) = 0 at z
  rwa [add_smul,e,one_smul,zero_add] at z

variable [CompactSpace D.carrier]

theorem total_lift (h₁ : Vanishes D.carrier F₂ 102) (h₂ : Vanishes D.carrier F₂ 103)
    (u : Red Target F₂ 102) (h : TrivialBelow u 4) :
    ∃ v : Red Target (ZMod 4) 106, coeff modTwo v.co = (u.square 4).co ∧
      total (ZMod 4) f (value v.co) = 0 := by
  let g := thenMap f cycle
  let j := thenMap g cycle
  obtain ⟨v,hv,he⟩ := joint_lift h₁ h₂ u (zero_value.mp (h 1 (by decide) (by decide)))
    (zero_value.mp (h 2 (by decide) (by decide))) [f,g,j]
  refine ⟨v,hv,?_⟩
  rw [total_apply,map_add,map_add,back_comp,back_comp cycle.f cycle.f,back_comp]
  exact (congrArg₂ (· + ·) (zero_value.mpr (he f (by simp)))
    (congrArg₂ (· + ·) (zero_value.mpr (he g (by simp))) (zero_value.mpr (he j (by simp))))).trans
    (by rw [zero_add,zero_add])

theorem edge_mod_four {s : Data (ZMod 4)} (h : Good s) (hr : Quiet s.r)
    (hs : SqFour s.reduced.h s.reduced.t)
    (h₁ : Vanishes D.carrier F₂ 102) (h₂ : Vanishes D.carrier F₂ 103) :
    back f.f (value s.sum) = 0 := by
  have he : back f.f (value s.reduced.sum) = 0 := by
    rw [← s.reduced.sq_sum hr hs,back_value]
    exact zero_value.mpr (s.reduced.low.square_pull_exact f
      (h₁ _ (s.reduced.low.dim.pull _) (s.reduced.low.closed.pull f.f.continuous)) 4)
  obtain ⟨v,hv,hz⟩ := total_lift f h₁ h₂ _ (s.reduced.below hr)
  let a := s.left.plus (s.middle.plus s.right)
  have e : Exact (coeff modTwo (a.diff v).co) := by
    rw [Red.diff_co,coeff_sub,← eq_value,hv,s.reduced.sq_sum hr hs]
    exact s.reduced_sum
  obtain ⟨t,ht⟩ := divide_two _ e
  have g := double_total f _ (h.total_zero f he t)
  rw [← ht,Red.diff_co,map_sub,map_sub,hz,sub_zero] at g
  exact triple_total f g

end Barratt.AS.Orbit

end
