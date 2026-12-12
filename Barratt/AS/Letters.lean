import Barratt.AS.Add

/-! The fourth-power attaching map on the circle. An interval primitive
for the pullback can be doubled by cutting the interval into halves. -/
noncomputable section
namespace Barratt.AS
open LoopFam
open scoped unitInterval
attribute [local instance] circle_compact circle_t2

def angular : C(I,S1.carrier) := Slot.circle

theorem angular_zero : angular 0 = S1.pt := Slot.circle_zero
theorem angular_one : angular 1 = S1.pt := Slot.circle_one

theorem angular_ends (t : I) (h : angular t = S1.pt) : t = 0 ∨ t = 1 := by
  obtain ⟨j,hj⟩ := (Chart.one_good.2.1 (fun _ => t)).mp h
  exact hj

theorem angular_collapse : Collapse angular S1.pt where
  onto := Chart.circle_surjective
  off x y h := by
    by_cases hn : angular x = S1.pt
    · exact .inl hn
    · exact .inr (congrFun (Chart.one_good.2.2 (fun _ => x) (fun _ => y) h hn) ())

def doubleCircle : S1.Map S1 where
  f := ⟨fun z : Circle => z^2,show Continuous (fun z : Circle => z^2) by fun_prop⟩
  base := show (1:Circle)^2 = 1 by simp

def fourCircle : S1.Map S1 := Based.thenMap doubleCircle doubleCircle

theorem four_apply (z : Circle) : fourCircle.f z = z^4 := (pow_mul z 2 2).symm

variable {R : Type} [Ring R]

theorem doubled (u : Red S1 R 1) :
    Null (pull angular (Red.pre doubleCircle u).co -
      (pull early (pull angular u.co) + pull late (pull angular u.co))) := by
  change Null (pull angular (pull doubleCircle.f u.co) - _)
  rw [pull_pull,pull_pull,pull_pull]
  refine paste (angular.continuous.comp early.continuous)
    (angular.continuous.comp late.continuous) (doubleCircle.f.continuous.comp angular.continuous)
    u.base ?_
  intro t
  change (((Slot.circle t)^2 = Slot.circle (early t) ∧ angular (late t) = S1.pt) ∨
    ((Slot.circle t)^2 = Slot.circle (late t) ∧ angular (early t) = S1.pt))
  rw [← Slot.circle_fold,Slot.fold]
  split
  · left
    rw [late_empty ‹_›,angular_zero]
    exact ⟨rfl,rfl⟩
  · right
    rw [early_full (le_of_not_ge ‹_›),angular_one]
    exact ⟨rfl,rfl⟩

def twice (w : Co I R) : Co I R := pull early w + pull late w

theorem double_primitive (u : Red S1 R 1) (w : Co I R)
    (h : Null (pull angular u.co - d w)) :
    Null (pull angular (Red.pre doubleCircle u).co - d (twice w)) := by
  have he := (h.pull early.continuous).add (h.pull late.continuous)
  rw [pull_sub,pull_sub,← d_pull,← d_pull,sub_add_sub_comm,← d_add] at he
  have ha := (doubled u).add he
  rw [sub_add_sub_cancel] at ha
  exact ha

theorem interval_exact (u : Red S1 R 1) : Exact (pull angular u.co) := by
  have h : (ContinuousMap.const I S1.pt).Homotopic angular := by
    refine ⟨{ toFun := fun p => angular (p.1 * p.2),continuous_toFun := by fun_prop
              map_zero_left := ?_, map_one_left := ?_ }⟩
    · intro t; rw [zero_mul]; exact angular_zero
    · intro t; rw [one_mul]
  exact (u.closed.homotopy_iff h).mp (u.closed.constant _)

theorem power_exact (kill : ∀ a : R, 4 • a = 0) (u : Red S1 R 1) :
    Exact (pull fourCircle.f u.co) := by
  obtain ⟨w,hw,h⟩ := (interval_exact u).primitive (u.dim.pull angular)
  let v := Red.pre fourCircle u
  have ht : Null (pull angular v.co - d (twice (twice w))) := by
    have e := double_primitive (Red.pre doubleCircle u) (twice w) (double_primitive u w h)
    change Null (pull angular (pull doubleCircle.f (pull doubleCircle.f u.co)) - _) at e
    rw [pull_pull doubleCircle.f] at e
    exact e
  have hl : Len 1 (twice (twice w)) := by
    have e : Len 1 (twice w) := (hw.pull _).add (hw.pull _)
    exact (e.pull _).add (e.pull _)
  apply angular_collapse.exact_of_pull v.base ht
  intro t he
  have hc : Germ t (d (twice (twice w))) := by
    have e : Germ t (pull angular v.co) :=
      Germ.pull (f := angular) (by rw [he]; exact v.base) angular.continuous.continuousAt
    simpa using e.sub (ht t)
  apply local_one hl hc
  have h₄ (a : R) : (a+a)+(a+a) = 0 := by
    rw [← two_nsmul,← two_nsmul,← mul_smul]
    exact kill a
  rcases angular_ends t he with rfl|rfl <;> simp [twice,h₄]

end Barratt.AS

end

/-! A supported degree-one cocycle on the genuine reduced Moore cone.
The unreduced cone is used only to extend the cochain. The primitive
is based, so the resulting cocycle descends across the entire base arc. -/
noncomputable section
namespace Barratt.AS

open scoped unitInterval
attribute [local instance] circle_compact circle_t2 Moore2_compact Moore2_t2

namespace Moore
abbrev J := Cone.Rel fourCircle
def data : Cone.Data fourCircle J := ⟨fun _ _ h => h⟩

theorem attach (z : Circle) : Quot.mk J (.inr (0,z)) = Quot.mk J (.inl (z^4)) := by
  rw [← four_apply]
  exact Quot.sound (Cone.Rel.attach (a := fourCircle) z)

def reduce : C(Quot J,Moore2.carrier) :=
  ⟨Quot.lift (Quot.mk ConeRel) (fun x y h => by
    cases h with
    | attach z =>
      change Quot.mk ConeRel (.inr (0,z)) = Quot.mk ConeRel (.inl (fourCircle.f z))
      rw [four_apply]
      exact Quot.sound (.attach z)
    | tip z w => exact (Quot.sound (.tip z)).trans (Quot.sound (.tip w)).symm),
    continuous_quot_lift _ continuous_quot_mk⟩

theorem collapse : Collapse reduce Moore2.pt where
  onto z := Quot.inductionOn z fun p => ⟨Quot.mk _ p,rfl⟩
  off := by
    intro x y
    induction x using Quot.inductionOn with | _ x =>
    induction y using Quot.inductionOn with | _ y =>
    intro h
    change Quot.mk ConeRel x = Quot.mk ConeRel y at h
    change Quot.mk ConeRel x = Moore2.pt ∨ Quot.mk J x = Quot.mk J y
    rw [Quot.eq] at h
    induction h with
    | rel _ _ h =>
      cases h with
      | attach z => exact .inr (attach z)
      | tip z => exact .inl (Quot.sound (.tip z))
      | base s => exact .inl (Quot.sound (.base s))
    | refl => exact .inr rfl
    | symm _ _ h ih =>
      exact ih.imp (fun e => (Quot.eq.mpr h).symm.trans e) Eq.symm
    | trans _ _ _ h _ ih ih' =>
      rcases ih with a|a
      · exact .inl a
      · exact ih'.imp (fun e => (Quot.eq.mpr h).trans e) (fun e => a.trans e)

variable {R : Type} [Ring R]

theorem supported (u : Red S1 R 1) {w : Co S1.carrier R} (hw : Germ S1.pt w)
    (x : Quot J) (hx : reduce x = Moore2.pt) : Germ x (Cone.extend data u w) := by
  let c := Cone.extend data u w
  have hb : Germ (Quot.mk J (.inl (1 : Circle))) c := Cone.extend_base data u w hw.nil
  let p : Moore2.carrier → Prop := Quot.lift (fun t => Germ (Quot.mk J t) c)
    (fun x y h => by
      cases h with
      | attach z => exact congrArg (fun t => Germ t c) (attach z)
      | tip z =>
        exact propext (iff_of_true (Cone.near_tip data u w _ rfl) hb)
      | base t =>
        exact propext (iff_of_true (Cone.extend_line data u w hw t) hb))
  have hp : p (reduce x) := hx.symm ▸ (show p Moore2.pt from hb)
  induction x using Quot.inductionOn with | _ x => exact hp

end Moore

variable {R : Type} [Ring R]

theorem moore_extend (kill : ∀ a : R, 4 • a = 0) (u : Red S1 R 1) :
    ∃ v : Red Moore2 R 1, Null (pull bottom.f v.co - u.co) := by
  obtain ⟨w,hw,h⟩ := (power_exact kill u).based_primitive (Red.pre fourCircle u).base
  let z := part 1 w
  have hz : Germ S1.pt z := by
    obtain ⟨S,hS,hs⟩ := hw
    exact ⟨S,hS,fun l hl => by simp [z,part,hs l hl]⟩
  have he : Null (pull fourCircle.f u.co - d z) := by
    have e := h.part (1+1)
    rw [part_sub,(u.dim.pull fourCircle.f).part,← d_part] at e
    exact e
  letI : CompactSpace (Quot Moore.J) := Quot.compactSpace
  obtain ⟨v,hv⟩ := Red.descent Moore.collapse
    (Cone.extend_len Moore.data u z (part_len 1 _))
    (Cone.extend_closed Moore.data u z he) (Moore.supported u hz)
  have e := hv.pull (Cone.lower (L := S1) (K := S1) Moore.J).continuous
  rw [pull_sub,pull_pull,Cone.extend_lower _ _ _ hz.nil] at e
  exact ⟨v,e⟩

theorem moore_class [Nontrivial R] (kill : ∀ a : R, 4 • a = 0) :
    ∃ v : Red Moore2 R 1, Strong (pull bottom.f v.co) := by
  obtain ⟨u,hu⟩ := at_circle R
  obtain ⟨v,hv⟩ := moore_extend kill u
  exact ⟨v,hu.of_null hv⟩

end Barratt.AS

end

/-! Naturality, modulo locally zero cochains, of the cocycles chosen by
descent on smash products and iterated reduced suspensions. -/
noncomputable section
namespace Barratt.AS
open scoped unitInterval
attribute [local instance] Based.sus_compact Based.sus_t2 Based.susp_compact Based.susp_t2
  Based.smash_compact Based.smash_t2

variable {X R : Type} [TopologicalSpace X] [Ring R]

theorem Null.chain {u v w : Co X R} (a : Null (u - v)) (b : Null (v - w)) : Null (u - w) := by
  simpa only [sub_add_sub_cancel] using a.add b

theorem Null.flip {u v : Co X R} (a : Null (u - v)) : Null (v - u) := by
  simpa only [neg_sub] using a.neg

namespace Red
variable {D E F G : Based} {n m : ℕ} [CompactSpace D.carrier] [T2Space D.carrier]
  [CompactSpace E.carrier] [T2Space E.carrier]

theorem sus_restrict (f : D.Map E) (u : Red E R n) (v : Red D R n)
    (h : Null (pull f.f u.co - v.co)) :
    Null (pull (Based.susMap f).f u.sus.co - v.sus.co) := by
  apply (sus_collapse D).null_of_pull
    ((pre (Based.susMap f) u.sus).base.sub v.sus.base)
  rw [pull_sub]
  have e := (sus_trace f u).cob
  change Null (pull D.meridian (pull (Based.susMap f).f u.sus.co) - rise (pull f.f u.co)) at e
  have a := rise_null h
  rw [rise_sub] at a
  exact e.chain (a.chain v.sus_pull.flip)

theorem susp_restrict (f : D.Map E) (u : Red E R n) (v : Red D R n)
    (h : Null (pull f.f u.co - v.co)) (k : ℕ) :
    Null (pull (Based.suspMap f k).f (u.susp k).co - (v.susp k).co) := by
  induction k with
  | zero => exact h
  | succ k ih => exact sus_restrict (Based.suspMap f k) (u.susp k) (v.susp k) ih

variable [CompactSpace F.carrier] [T2Space F.carrier]
  [CompactSpace G.carrier] [T2Space G.carrier]

theorem smash_restrict (f : D.Map E) (g : F.Map G)
    (p : (D.smash F).Map (E.smash G))
    (h : ∀ x y, p.f (D.pair F (x,y)) = E.pair G (f.f x,g.f y))
    (u : Red E R n) (v : Red G R m) :
    Null (pull p.f (u.smash v).co - ((pre f u).smash (pre g v)).co) := by
  apply (smash_collapse D F).null_of_pull
    ((pre p (u.smash v)).base.sub ((pre f u).smash (pre g v)).base)
  have hc := (u.smash_pull v).pull (f.f.continuous.prodMap g.f.continuous)
  change Null (pull (Prod.map f.f g.f) (pull (E.pair G) (u.smash v).co) -
      pull (Prod.map f.f g.f) (cross u.co v.co)) at hc
  rw [cross_pull,pull_pull] at hc
  have eq : (E.pair G ∘ Prod.map f.f g.f) = p.f ∘ D.pair F :=
    funext fun x => (h x.1 x.2).symm
  rw [eq,← pull_pull] at hc
  rw [pull_sub]
  exact hc.chain ((pre f u).smash_pull (pre g v)).flip

omit [CompactSpace D.carrier] [T2Space D.carrier] in
theorem pre_copy (v : Red D R n) : pre (copy D) v = v := by
  cases v with
  | mk co dim closed base =>
    have h : (copy D).f.toFun = id := rfl
    simp [pre,copy,show (⇑(ContinuousMap.id D.carrier)) = id from h]

end Red
end Barratt.AS

end

/-! The three letters used by the ccab test. They are defined on Y,
with the b letter obtained from the pinch. Their restrictions are
identified at the level of cochain germs. -/
noncomputable section
namespace Barratt.AS
open UpperSlot
attribute [local instance] based_nonempty circle_compact circle_t2 HP2_compact HP2_t2
  Moore2_compact Moore2_t2 upper_compact upper_t2 Based.smash_compact Based.smash_t2
  Based.sus_compact Based.sus_t2 Based.susp_compact Based.susp_t2 Samelson.A_compact
  Samelson.A_t2 Y_compact Y_t2 top_compact top_t2 V_compact V_t2

variable {R : Type} [Ring R]

theorem cup_sub_right {T : Type} (u v w : Co T R) : cup u (v-w) = cup u v - cup u w := by
  funext l
  induction l generalizing u with
  | nil => simp
  | cons x l ih =>
    rw [cup_cons,ih,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,cup_cons,cup_cons,mul_sub]
    abel

theorem Red.smash_congr {D E : Based} [CompactSpace D.carrier] [T2Space D.carrier]
    [CompactSpace E.carrier] [T2Space E.carrier] {n m : ℕ}
    (u a : Red D R n) (v b : Red E R m) (h : Null (u.co-a.co)) (k : Null (v.co-b.co)) :
    Null ((u.smash v).co - (a.smash b).co) := by
  apply (smash_collapse D E).null_of_pull ((u.smash v).base.sub (a.smash b).base)
  rw [pull_sub]
  have x := h.cross_left v.co
  rw [sub_cross] at x
  have y := (k.pull (continuous_snd (X := D.carrier))).cup_right (pull Prod.fst a.co)
  rw [pull_sub,cup_sub_right] at y
  exact (u.smash_pull v).chain (x.chain (y.chain (a.smash_pull b).flip))

structure Letters (R : Type) [Ring R] where
  j : Red Moore2 R 1
  h : Red HP2 R 4
  p : Red U R 8
  loop : Strong (pull bottom.f j.co)
  low : Strong (pull CellMap.low.f h.co)
  high : Strong (pull CellMap.high.f p.co)

namespace Letters

def make [Nontrivial R] (kill : ∀ a : R, 4 • a = 0) : Letters R :=
  ⟨(moore_class kill).choose,(projective_class R).choose,(upper_class R).choose,
   (moore_class kill).choose_spec,(projective_class R).choose_spec,(upper_class R).choose_spec⟩

def mod2 : Letters (ZMod 2) := make (by decide)
def mod4 : Letters (ZMod 4) := by
  letI : Nontrivial (ZMod 4) := ⟨⟨0,1,by decide⟩⟩
  exact make (by decide)

variable (l : Letters R)

def i := Red.pre bottom l.j
def a : Red Y R 23 := (l.j.smash l.h).susp 18
def c : Red Y R 27 := (l.j.smash (Red.pre UpperSlot.p l.p)).susp 18
def b : Red TopA R 24 := upperB l.i l.h
def bY : Red Y R 24 := Red.pre q l.b

theorem incA : Null (pull Slot.inc.f l.a.co - (lowerA l.i l.h).co) := by
  have e := Red.smash_restrict bottom (copy HP2) (Based.smashRight bottom HP2)
    (fun _ _ => rfl) l.j l.h
  rw [Red.pre_copy] at e
  exact Red.susp_restrict _ _ _ e 18

theorem incC : Null (pull Slot.inc.f l.c.co - pull project.f (upperC l.i l.p).co) := by
  have e := Red.smash_restrict bottom (copy HP2) (Based.smashRight bottom HP2)
    (fun _ _ => rfl) l.j (Red.pre UpperSlot.p l.p)
  have f := Red.smash_restrict (copy S1) UpperSlot.p (Based.smashLeft S1 UpperSlot.p)
    (fun _ _ => rfl) l.i l.p
  rw [Red.pre_copy] at e f
  exact (Red.susp_restrict _ _ _ e 18).chain (Red.susp_restrict _ _ _ f 18).flip

theorem fundamental :
    Strong (pull CellMap.characteristic.f (distinguished l.i l.h l.p).co) :=
  detect_characteristic l.i l.h l.p l.loop l.low l.high

end Letters
end Barratt.AS

end
