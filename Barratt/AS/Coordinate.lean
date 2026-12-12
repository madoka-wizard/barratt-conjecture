import Barratt.AS.CellSizes

/-! Reading a class on the product before identifying the wedge. -/
noncomputable section
namespace Barratt.AS
open scoped unitInterval
open Display
attribute [local instance] Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A B C : Based} {n m k : ℕ} {R : Type} [Ring R]

def Displays (f : Display X A) (v : Red A R n) (u : Co X R) :=
  Null (pull f.q v.co - u)

namespace Displays

theorem unit (u : Red A R n) : Displays (Display.unit A) u u.co := by
  change Null (pull id u.co - u.co)
  rw [pull_id]; exact Null.myself _

variable {f : Display X A} {g : Display Y B}
  {a : Red A R n} {b : Red B R m} {u : Co X R} {v : Co Y R}

theorem reindex (h : Displays f a u) (e : Y ≃ₜ X) :
    Displays (f.reindex e) a (pull e u) := by
  have t := Null.pull h e.continuous
  rw [pull_sub,pull_pull] at t; exact t

variable [CompactSpace A.carrier] [T2Space A.carrier]
  [CompactSpace B.carrier] [T2Space B.carrier]

theorem smash (h : Displays f a u) (e : Displays g b v) :
    Displays (f.smash g) (a.smash b) (cross u v) := by
  have t := (a.smash_pull b).pull (f.q.continuous.prodMap g.q.continuous)
  rw [pull_sub,pull_pull,cross_pull] at t
  exact t.chain (Null.cross_congr h e)

theorem sus (h : Displays f a u) : Displays f.sus a.sus (rise u) := by
  have t := a.sus_pull.pull ((continuous_id (X := I)).prodMap f.q.continuous)
  rw [pull_sub,pull_pull,rise_pull] at t
  have s := rise_null h
  rw [rise_sub] at s
  exact t.chain s

variable [CompactSpace X]
omit [CompactSpace B.carrier] [T2Space B.carrier] in
theorem compare {g : Display X B} {w : Co X R}
    (h : Displays f a u) (e : Displays g b w) (j : A.Map B)
    (hj : ∀ x, j.f (f.q x) = g.q x)
    (ha : Away (fun x => f.q x = A.pt) (w - u)) :
    Carries j a b := by
  obtain ⟨z,hz,_,hg⟩ := ha
  apply eq_value.mpr
  apply f.proj.exact_of_pull ((Red.pre j b).base.sub a.base) _ hg
  change Null (pull f.q (pull j.f b.co - a.co) - d z)
  rw [pull_sub,pull_pull,show j.f ∘ f.q = g.q from funext hj]
  exact (Null.minus e h).chain hz

end Displays

variable [CompactSpace A.carrier] [T2Space A.carrier]
  [CompactSpace B.carrier] [T2Space B.carrier] [CompactSpace C.carrier] [T2Space C.carrier]

theorem carries_assoc (u : Red A R n) (v : Red B R m) (w : Red C R k) :
    Carries (Arrange.assoc A B C).map (u.smash (v.smash w)) ((u.smash v).smash w) := by
  have a := (Displays.unit u).smash ((Displays.unit v).smash (Displays.unit w))
  have b := (((Displays.unit u).smash (Displays.unit v)).smash
    (Displays.unit w)).reindex (Homeomorph.prodAssoc _ _ _).symm
  apply a.compare b _ (fun x => Arrange.assoc_apply _ _ _ x.1 x.2.1 x.2.2)
  refine ⟨0,?_,rfl,fun _ _ => Null.zero _⟩
  rw [d_zero,sub_zero,show pull (Homeomorph.prodAssoc _ _ _).symm
    (cross (cross u.co v.co) w.co) = _ from cross_assoc u.co v.co w.co]
  exact Null.myself _

end Barratt.AS

end

/-! No change of sign when an even-dimensional factor moves to
the right. The primitive descends through the wedge. -/
noncomputable section
namespace Barratt.AS
open Filter Set Topology
attribute [local instance] Based.smash_compact Based.smash_t2 based_nonempty

variable {A B : Based} [CompactSpace A.carrier] [T2Space A.carrier]
  [CompactSpace B.carrier] [T2Space B.carrier] {n m : ℕ} {R : Type} [CommRing R]

theorem carries_swap (u : Red A R n) (v : Red B R m) (he : n%2 = 0) (hm : 0 < m) :
    Carries (Arrange.swap A B).map (u.smash v) (v.smash u) := by
  cases m with
  | zero => omega
  | succ m =>
    have a := (Displays.unit u).smash (Displays.unit v)
    have b := ((Displays.unit v).smash (Displays.unit u)).reindex (Homeomorph.prodComm _ _)
    apply a.compare b _ (fun x => Arrange.swap_apply _ _ x.1 x.2)
    have k := exchange_even (v.dim.pull (Prod.snd : A.carrier × B.carrier → _))
      (u.dim.pull Prod.fst) (v.closed.pull continuous_snd) (u.closed.pull continuous_fst) he
    have e : pull (Homeomorph.prodComm A.carrier B.carrier) (cross v.co u.co) =
        cup (pull Prod.snd v.co) (pull Prod.fst u.co) := by
      rw [cross,pull_cup,pull_pull,pull_pull]; rfl
    rw [e]
    apply k.limit
    rintro ⟨x,y⟩ h
    rcases (A.smash_eq_base_iff B x y).mp h with rfl|rfl
    · exact .inr (Germ.pull (f := Prod.fst) u.base continuous_fst.continuousAt)
    · exact .inl (Germ.pull (f := Prod.snd) v.base continuous_snd.continuousAt)

end Barratt.AS

end

/-! Compatibility of the suspension cutoff with exterior products.
The two cutoffs need not agree across the equator. Their difference
is a primitive supported off every collapsed face. -/
noncomputable section
namespace Barratt.AS
open Filter Set Topology
open scoped unitInterval
attribute [local instance] Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  based_nonempty

variable {X R : Type} [TopologicalSpace X] [Ring R]

theorem gate_cup_germ {x : X} {S : Set X} {u v : Co X R} (hu : u [] = 0)
    (h : Sᶜ ∈ 𝓝 x ∨ S ∈ 𝓝 x ∨ Germ x u ∨ Germ x v) :
    Germ x (cup (gate S u) v - gate S (cup u v)) := by
  rcases h with g|g|g|g
  · exact ((gate_outside g hu).cup_left _).sub (gate_outside g rfl)
  · have e := (gate_inside g u).cup_left v
    rw [cup_sub] at e
    simpa only [sub_sub_sub_cancel_right] using e.sub (gate_inside g (cup u v))
  · exact ((g.gate _).cup_left _).sub ((g.cup_left _).gate _)
  · exact (g.cup_right _).sub ((g.cup_right _).gate _)

theorem gate_cup_diff [Nonempty X] {S : Set X} {u v : Co X R}
    (hu : u [] = 0) (hv : Closed v) :
    Null (cup (d (gate S u)) v - d (gate S (cup u v)) -
      d (cup (gate S u) v - gate S (cup u v))) := by
  rw [d_sub,d_cup _ _ hv.nil,gate_nil,hu,scale_zero,sub_zero,
    sub_sub_sub_cancel_right,show ∀ a b : Co X R, a - (a+b) = -b by intros; abel]
  exact (Null.cup_right hv _).neg

variable {A B : Based} [CompactSpace A.carrier] [T2Space A.carrier]
  [CompactSpace B.carrier] [T2Space B.carrier] {n m : ℕ}

theorem carries_outer (u : Red A R n) (v : Red B R m) :
    Carries (Arrange.outer A B).map (u.smash v).sus (u.sus.smash v) := by
  have a := ((Displays.unit u).smash (Displays.unit v)).sus
  have b := ((Displays.unit u).sus.smash (Displays.unit v)).reindex
      (Homeomorph.prodAssoc _ _ _).symm
  apply a.compare b _ (fun x => Arrange.outer_apply _ _ x.1 x.2.1 x.2.2)
  let T := A.carrier × B.carrier
  let f : C(I × T,A.carrier) := ⟨fun p : I × A.carrier × B.carrier => p.2.1,by fun_prop⟩
  let g : C(I × T,B.carrier) := ⟨fun p : I × A.carrier × B.carrier => p.2.2,by fun_prop⟩
  let r := pull f u.co
  let s := pull g v.co
  have he : pull (Homeomorph.prodAssoc I A.carrier B.carrier).symm (cross (rise u.co) v.co) =
      cup (d (gate (upper T) r)) s := by
    simp only [cross,rise,ramp,pull_cup,pull_pull,← d_pull,gate_pull]
    rfl
  have hd : rise (cross u.co v.co) = d (gate (upper T) (cup r s)) := by
    simp only [rise,ramp,cross,pull_cup,pull_pull]
    rfl
  rw [he,hd]
  have hr : r [] = 0 := u.base.nil
  refine ⟨_,gate_cup_diff hr (v.closed.pull g.continuous),?_,?_⟩
  · rw [Pi.sub_apply,cup_nil,gate_nil,cup_nil,sub_zero]
  · rintro ⟨t,x,y⟩ h
    apply gate_cup_germ hr
    rcases ((A.smash B).meridian_eq_base_iff t (A.pair B (x,y))).mp h with rfl|rfl|e
    · left
      apply mem_of_superset ((isOpen_lt
        (show Continuous (fun p : I × T => (p.1:ℝ)) by fun_prop)
        (continuous_const (y := (1/2:ℝ)))).mem_nhds (by norm_num))
      exact fun p hp => not_lt_of_ge (le_of_lt (show (p.1:ℝ) < 1/2 from hp))
    · exact .inr (.inl ((isOpen_lt continuous_const
        (show Continuous (fun p : I × T => (p.1:ℝ)) by fun_prop)).mem_nhds (by norm_num)))
    · right; right
      rcases (A.smash_eq_base_iff B x y).mp e with rfl|rfl
      · exact .inl (Germ.pull (f := f) u.base f.continuous.continuousAt)
      · exact .inr (Germ.pull (f := g) v.base g.continuous.continuousAt)

end Barratt.AS

end

/-! Move an even factor through a string of suspensions, and
interchange the last two factors within nested products. -/
noncomputable section
namespace Barratt.AS
open Based
attribute [local instance] Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2

variable {A B C D : Based} [CompactSpace A.carrier] [T2Space A.carrier]
  [CompactSpace B.carrier] [T2Space B.carrier] [CompactSpace C.carrier] [T2Space C.carrier]
  [CompactSpace D.carrier] [T2Space D.carrier] {n m k l : ℕ} {R : Type} [CommRing R]

theorem carries_push (u : Red A R n) (v : Red B R m) (j : ℕ) :
    Carries (Arrange.push A B j).map ((u.smash v).susp j) ((u.susp j).smash v) := by
  induction j with
  | zero => exact Carries.self _
  | succ j ih =>
    have e : Carries (Arrange.push A B j).sus.map ((u.smash v).susp j).sus
        ((u.susp j).smash v).sus := by
      apply (ih.susp 1).modif
      intro x
      obtain ⟨⟨t,z⟩,rfl⟩ := (sus_collapse _).onto x
      exact ((Arrange.push A B j).sus_apply t z).symm
    exact e.trans (carries_outer _ _)

def turn (A B C : Based) [CompactSpace A.carrier] [T2Space A.carrier]
    [CompactSpace B.carrier] [T2Space B.carrier] [CompactSpace C.carrier] [T2Space C.carrier] :
    ((A.smash B).smash C).Map ((A.smash C).smash B) :=
  thenMap (Arrange.assoc A B C).symm.map
    (thenMap (tensorMap (copy A) (Arrange.swap B C).map) (Arrange.assoc A C B).map)

theorem carries_turn (u : Red A R n) (v : Red B R m) (w : Red C R k)
    (h : m%2 = 0) (e : 0 < k) :
    Carries (turn A B C) ((u.smash v).smash w) ((u.smash w).smash v) :=
  (carries_assoc u v w).reverse.trans
    (((Carries.self u).smash (carries_swap v w h e)).trans (carries_assoc u w v))

def gather (A B C D : Based) [CompactSpace A.carrier] [T2Space A.carrier]
    [CompactSpace B.carrier] [T2Space B.carrier] [CompactSpace C.carrier] [T2Space C.carrier]
    [CompactSpace D.carrier] [T2Space D.carrier] :
    ((A.smash B).smash (C.smash D)).Map (((A.smash C).smash B).smash D) :=
  thenMap (Arrange.assoc (A.smash B) C D).map (tensorMap (turn A B C) (copy D))

theorem carries_gather (u : Red A R n) (v : Red B R m) (w : Red C R k) (t : Red D R l)
    (h : m%2 = 0) (e : 0 < k) :
    Carries (gather A B C D) ((u.smash v).smash (w.smash t)) (((u.smash w).smash v).smash t) :=
  (carries_assoc _ _ _).trans ((carries_turn u v w h e).smash (Carries.self t))

end Barratt.AS

end

/-! Unsigned coordinate changes with binary coefficients. The cup-one
homotopy respects the entire collapsed locus. -/
noncomputable section
namespace Barratt.AS
open Based
open scoped unitInterval
attribute [local instance] Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2

variable {A B C D : Based} [CompactSpace A.carrier] [T2Space A.carrier]
  [CompactSpace B.carrier] [T2Space B.carrier] [CompactSpace C.carrier] [T2Space C.carrier]
  [CompactSpace D.carrier] [T2Space D.carrier] {n m k l : ℕ}

theorem binary_exchange {T : Type} [TopologicalSpace T] {u v : Co T F₂}
    (hu : Closed u) (hv : Closed v) :
    Away (fun x => Germ x u ∨ Germ x v) (cup u v - cup v u) := by
  refine ⟨higher 1 u v,?_,higher_nil _ _ _,fun x e => e.elim (fun h => h.higher_left _ _)
    (fun h => h.higher_right _ _)⟩
  rw [sub_two (cup u v) (cup v u),d_higher u v 0,higher_zero,higher_zero,← sub_sub,← sub_sub,sub_self,zero_sub]
  exact (Null.higher_left hu _ _).neg.sub (Null.higher_right hv _ _)

theorem swap_two (u : Red A F₂ n) (v : Red B F₂ m) :
    Carries (Arrange.swap A B).map (u.smash v) (v.smash u) := by
  have a := (Displays.unit u).smash (Displays.unit v)
  have b := ((Displays.unit v).smash (Displays.unit u)).reindex (Homeomorph.prodComm _ _)
  apply a.compare b _ (fun x => Arrange.swap_apply _ _ x.1 x.2)
  have e : pull (Homeomorph.prodComm A.carrier B.carrier) (cross v.co u.co) =
      cup (pull Prod.snd v.co) (pull Prod.fst u.co) := by
    rw [cross,pull_cup,pull_pull,pull_pull]; rfl
  rw [e,cross]
  apply (binary_exchange (v.closed.pull continuous_snd) (u.closed.pull continuous_fst)).limit
  rintro ⟨x,y⟩ h
  rcases (A.smash_eq_base_iff B x y).mp h with rfl|rfl
  · exact .inr (Germ.pull (f := Prod.fst) u.base continuous_fst.continuousAt)
  · exact .inl (Germ.pull (f := Prod.snd) v.base continuous_snd.continuousAt)

theorem turn_two (u : Red A F₂ n) (v : Red B F₂ m) (w : Red C F₂ k) :
    Carries (turn A B C) ((u.smash v).smash w) ((u.smash w).smash v) :=
  (carries_assoc u v w).reverse.trans
    (((Carries.self u).smash (swap_two v w)).trans (carries_assoc u w v))

theorem gather_two (u : Red A F₂ n) (v : Red B F₂ m) (w : Red C F₂ k) (t : Red D F₂ l) :
    Carries (gather A B C D) ((u.smash v).smash (w.smash t)) (((u.smash w).smash v).smash t) :=
  (carries_assoc _ _ _).trans ((turn_two u v w).smash (Carries.self t))

def rightward (A B : Based) [CompactSpace A.carrier] [T2Space A.carrier]
    [CompactSpace B.carrier] [T2Space B.carrier] : (A.smash B).sus.Map (A.smash B.sus) :=
  thenMap (susMap (Arrange.swap A B).map)
    (thenMap (Arrange.outer B A).map (Arrange.swap B.sus A).map)

theorem rightward_apply (t : I) (x : A.carrier) (y : B.carrier) :
    (rightward A B).f ((A.smash B).meridian (t,A.pair B (x,y))) =
      A.pair B.sus (x,B.meridian (t,y)) := by
  change (Arrange.swap B.sus A).e ((Arrange.outer B A).e
    ((B.smash A).meridian (t,(Arrange.swap A B).e (A.pair B (x,y))))) = _
  rw [Arrange.swap_apply,Arrange.outer_apply,Arrange.swap_apply]

theorem carries_rightward (u : Red A F₂ n) (v : Red B F₂ m) :
    Carries (rightward A B) (u.smash v).sus (u.smash v.sus) :=
  ((swap_two u v).susp 1).trans ((carries_outer v u).trans (swap_two _ _))

end Barratt.AS

end

/-! Separating pairs of suspension coordinates. -/
noncomputable section
namespace Barratt.AS
open Based
open scoped unitInterval
attribute [local instance] Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2

variable {A B C D : Based} [CompactSpace A.carrier] [T2Space A.carrier]
  [CompactSpace B.carrier] [T2Space B.carrier] [CompactSpace C.carrier] [T2Space C.carrier]
  [CompactSpace D.carrier] [T2Space D.carrier] {n m k l : ℕ}

omit [CompactSpace A.carrier] [T2Space A.carrier] [CompactSpace B.carrier] [T2Space B.carrier]
  [CompactSpace C.carrier] [T2Space C.carrier] in
theorem then_f (f : A.Map B) (g : B.Map C) (x : A.carrier) :
    (thenMap f g).f x = g.f (f.f x) := rfl

omit [CompactSpace A.carrier] [T2Space A.carrier] [CompactSpace B.carrier] [T2Space B.carrier] in
theorem sus_f (f : A.Map B) (t : I) (x : A.carrier) :
    (susMap f).f (A.meridian (t,x)) = B.meridian (t,f.f x) := rfl

omit [CompactSpace A.carrier] [T2Space A.carrier] in
theorem copy_f (x : A.carrier) : (copy A).f x = x := rfl

theorem outer_f (t : I) (x : A.carrier) (y : B.carrier) :
    (Arrange.outer A B).map.f ((A.smash B).meridian (t,A.pair B (x,y))) =
      A.sus.pair B (A.meridian (t,x),y) := Arrange.outer_apply _ _ _ _ _

section
variable (A B : Based) [CompactSpace A.carrier] [T2Space A.carrier]
  [CompactSpace B.carrier] [T2Space B.carrier]

def toLeft : (A.smash B).sus.sus.Map (A.sus.sus.smash B) :=
  thenMap (susMap (Arrange.outer A B).map) (Arrange.outer A.sus B).map

def toRight : (A.smash B).sus.sus.Map (A.smash B.sus.sus) :=
  thenMap (susMap (rightward A B)) (rightward A B.sus)

def splitTwo : (A.smash B).sus.sus.Map (A.sus.smash B.sus) :=
  thenMap (susMap (rightward A B)) (Arrange.outer A B.sus).map

def splitFlipped : (A.smash B).sus.sus.Map (A.sus.smash B.sus) :=
  thenMap (susMap (Arrange.outer A B).map) (rightward A.sus B)
end

theorem toLeft_apply (s t : I) (x : A.carrier) (y : B.carrier) :
    (toLeft A B).f ((A.smash B).sus.meridian (s,(A.smash B).meridian (t,A.pair B (x,y)))) =
      A.sus.sus.pair B (A.sus.meridian (s,A.meridian (t,x)),y) := by
  rw [toLeft,then_f,sus_f,outer_f,outer_f]

theorem toRight_apply (s t : I) (x : A.carrier) (y : B.carrier) :
    (toRight A B).f ((A.smash B).sus.meridian (s,(A.smash B).meridian (t,A.pair B (x,y)))) =
      A.pair B.sus.sus (x,B.sus.meridian (s,B.meridian (t,y))) := by
  rw [toRight,then_f,sus_f,rightward_apply,rightward_apply]

theorem splitTwo_apply (s t : I) (x : A.carrier) (y : B.carrier) :
    (splitTwo A B).f ((A.smash B).sus.meridian (s,(A.smash B).meridian (t,A.pair B (x,y)))) =
      A.sus.pair B.sus (A.meridian (s,x),B.meridian (t,y)) := by
  rw [splitTwo,then_f,sus_f,rightward_apply,outer_f]

theorem splitFlipped_apply (s t : I) (x : A.carrier) (y : B.carrier) :
    (splitFlipped A B).f ((A.smash B).sus.meridian (s,
      (A.smash B).meridian (t,A.pair B (x,y)))) =
      A.sus.pair B.sus (A.meridian (t,x),B.meridian (s,y)) := by
  rw [splitFlipped,then_f,sus_f,outer_f,rightward_apply]

variable (u : Red A F₂ n) (v : Red B F₂ m)

theorem carries_toLeft :
    Carries (toLeft A B) (u.smash v).sus.sus (u.sus.sus.smash v) :=
  ((carries_outer u v).susp 1).trans (carries_outer _ _)

theorem carries_toRight :
    Carries (toRight A B) (u.smash v).sus.sus (u.smash v.sus.sus) :=
  ((carries_rightward u v).susp 1).trans (carries_rightward _ _)

theorem carries_splitTwo :
    Carries (splitTwo A B) (u.smash v).sus.sus (u.sus.smash v.sus) :=
  ((carries_rightward u v).susp 1).trans (carries_outer _ _)

theorem carries_splitFlipped :
    Carries (splitFlipped A B) (u.smash v).sus.sus (u.sus.smash v.sus) :=
  ((carries_outer u v).susp 1).trans (carries_rightward _ _)

end Barratt.AS

end

/-! Arrange the four chronological factors into two adjacent pairs. -/
noncomputable section
namespace Barratt.AS
open Based
open scoped unitInterval
attribute [local instance] Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2

variable {A B C D : Based} [CompactSpace A.carrier] [T2Space A.carrier]
  [CompactSpace B.carrier] [T2Space B.carrier] [CompactSpace C.carrier] [T2Space C.carrier]
  [CompactSpace D.carrier] [T2Space D.carrier] {n m k l : ℕ}

theorem assoc_f (x : A.carrier) (y : B.carrier) (z : C.carrier) :
    (Arrange.assoc A B C).map.f (A.pair _ (x,B.pair _ (y,z))) =
      (A.smash B).pair _ (A.pair _ (x,y),z) := Arrange.assoc_apply _ _ _ _ _ _

theorem unassoc_f (x : A.carrier) (y : B.carrier) (z : C.carrier) :
    (Arrange.assoc A B C).symm.map.f ((A.smash B).pair _ (A.pair _ (x,y),z)) =
      A.pair _ (x,B.pair _ (y,z)) := by
  exact ((Arrange.assoc A B C).e.symm_apply_eq).mpr (assoc_f x y z).symm

theorem swap_f (x : A.carrier) (y : B.carrier) :
    (Arrange.swap A B).map.f (A.pair B (x,y)) = B.pair A (y,x) :=
  Arrange.swap_apply _ _ _ _

theorem turn_f (x : A.carrier) (y : B.carrier) (z : C.carrier) :
    (turn A B C).f ((A.smash B).pair _ (A.pair _ (x,y),z)) =
      (A.smash C).pair _ (A.pair _ (x,z),y) := by
  rw [turn,then_f,then_f,unassoc_f,tensor_apply,swap_f,copy_f,assoc_f]

def groupPairs (A B C D : Based) [CompactSpace A.carrier] [T2Space A.carrier]
    [CompactSpace B.carrier] [T2Space B.carrier] [CompactSpace C.carrier] [T2Space C.carrier]
    [CompactSpace D.carrier] [T2Space D.carrier] :
    ((A.smash B).smash (C.smash D)).Map ((C.smash A).smash (B.smash D)) :=
  thenMap (gather A B C D)
    (thenMap (Arrange.assoc (A.smash C) B D).symm.map
      (tensorMap (Arrange.swap A C).map (copy (B.smash D))))

theorem groupPairs_apply (x : A.carrier) (y : B.carrier) (z : C.carrier) (w : D.carrier) :
    (groupPairs A B C D).f ((A.smash B).pair _ (A.pair B (x,y),C.pair D (z,w))) =
      (C.smash A).pair _ (C.pair A (z,x),B.pair D (y,w)) := by
  rw [groupPairs,then_f,then_f,gather,then_f,assoc_f,tensor_apply,copy_f,turn_f,
    unassoc_f,tensor_apply,swap_f,copy_f]

theorem carries_groupPairs (u : Red A F₂ n) (v : Red B F₂ m) (w : Red C F₂ k)
    (r : Red D F₂ l) :
    Carries (groupPairs A B C D) ((u.smash v).smash (w.smash r))
      ((w.smash u).smash (v.smash r)) :=
  (gather_two u v w r).trans ((carries_assoc (u.smash w) v r).reverse.trans
    ((swap_two u w).smash (Carries.self (v.smash r))))

end Barratt.AS

end
