import Barratt.Pairing.Outer

/-! The target has cells only in dimensions 48, 49, 52, 53, 56, 57.
Two further dimensions can occur in the mapping cone. -/
noncomputable section
namespace Barratt.Pairing
open AS Based Bands Hit
open scoped unitInterval
attribute [local instance] Y_compact Y_t2 X_compact X_t2 q_compact q_t2 top_compact top_t2
  Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2


open Sphere
attribute [local instance] Cone.moore_compact Cone.moore_t2 Cone.compact Cone.t2

attribute [local instance] circle_compact circle_t2 HP2_compact HP2_t2 Moore2_compact Moore2_t2

def leftCells := (moore_cells.smash plane_cells).susp 18
def rightCells := ((circle_cells.susp 1).smash plane_cells).susp 19
def targetCells := leftCells.smash rightCells
def rank := (delay 19 ∘ planeSizes ∘ delay 1 ∘ delay 1)
  ∘ (delay 18 ∘ planeSizes ∘ mooreSizes)

theorem sizes : Budget V (rank pointBits) := targetCells.sizes

theorem delay_support {p : Sizes} {n k : ℕ} (h : delay k p n ≠ 0) :
    ∃ i, p i ≠ 0 ∧ n = i+k := by
  unfold delay at h
  split at h
  · exact ⟨_,h,by omega⟩
  · contradiction

theorem plane_support {p : Sizes} {n : ℕ} (h : planeSizes p n ≠ 0) :
    ∃ i, p i ≠ 0 ∧ (n = i+4 ∨ n = i+8) := by
  by_cases e : delay 4 p n = 0
  · rw [planeSizes,e,zero_add] at h
    obtain ⟨i,hi,rfl⟩ := delay_support h
    obtain ⟨j,hj,rfl⟩ := delay_support hi
    exact ⟨_,hj,.inr rfl⟩
  obtain ⟨i,hi,rfl⟩ := delay_support e
  exact ⟨_,hi,.inl rfl⟩

theorem moore_support {n : ℕ} (h : mooreSizes pointBits n ≠ 0) :
    n = 1 ∨ n = 2 := by
  simp only [mooreSizes,delay,pointBits] at h
  split_ifs at h <;> omega

theorem sparse {n : ℕ} (a : n ≠ 48) (b : n ≠ 49) (c : n ≠ 52)
    (d : n ≠ 53) (e : n ≠ 56) (f : n ≠ 57) :
    Vanishes V.carrier F₂ n := by
  have g : rank pointBits n = 0 := by
    by_contra ht
    obtain ⟨t,ht,et⟩ := delay_support ht
    obtain ⟨s,hs,es⟩ := plane_support ht
    obtain ⟨r,hr,er⟩ := delay_support hs
    obtain ⟨q,hq,eq⟩ := delay_support hr
    obtain ⟨p,hp,ep⟩ := delay_support hq
    obtain ⟨o,ho,eo⟩ := plane_support hp
    have := moore_support ho
    omega
  have h := sizes n
  rw [g] at h
  exact h.vanishes

theorem lower_window {n : ℕ} (k : ℕ) (e : n+3 ≠ 102) (g : n+3 ≠ 103) :
    Vanishes (Moore k).sus.carrier F₂ (n+3) :=
  (Cone.reduced_vanish dir k (s := 100) (by decide)
    (n := n) (by omega) (by omega)).sus (Cone.reducedCollar dir k)

abbrev Mapping {k : ℕ} (f : Extension k) := Cone.model (alpha f.map)

theorem gap {n k : ℕ} (f : Extension k) (lo : 57 < n+4) (hi : n+4 < 103) :
    Vanishes (Mapping f).carrier F₂ (n+4) :=
  Cone.vanish (alpha f.map) (sparse (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)) (lower_window k (by omega) (by omega))

theorem low_exact {n k : ℕ} (f : Extension k) (hi : n+4 < 103)
    (v : Red (Mapping f) F₂ (n+4))
    (h : Exact (pull (Cone.base (alpha f.map)).f v.co)) : Exact v.co :=
  Cone.exact_over v.closed v.dim h (lower_window k (by omega) (by omega))

end Barratt.Pairing

end

/-! Any purported eighth-power filling produces a mapping cone
with a nonzero product of classes in degrees 48 and 56. -/
noncomputable section
namespace Barratt.Pairing
open AS Based Bands Hit
open scoped unitInterval
attribute [local instance] Y_compact Y_t2 X_compact X_t2 q_compact q_t2 top_compact top_t2
  Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2


open Sphere
attribute [local instance] Cone.moore_compact Cone.moore_t2 Cone.compact Cone.t2

def lowerMap {k : ℕ} (f : Extension k) := Cone.base (alpha f.map)

theorem tint_carries {n : ℕ} (u : Red V F₂ n) (b : Bool) :
    Carries (tint b) u u := by
  have g := u.closed.back (tint_hom b)
  rw [AS.back_value,AS.back_value,show ⇑(ContinuousMap.id V.carrier) = id from rfl,pull_id] at g
  exact g.symm

theorem extended {n k : ℕ} (f : Extension k) (v : Red V F₂ (n+3)) (b : Bool) (hn : n+3 < 102) :
    ∃ U : Red (Mapping f) F₂ (n+3), pull (lowerMap f).f U.co = pull (tint b).f v.co ∧
      Germ (Cone.tip (alpha f.map)) U.co ∧ Carries (lowerMap f) v U := by
  obtain ⟨U,hu,hg⟩ := Hopf.extend_red (alpha f.map) (Red.pre (tint b) v)
    (lower_window k (by omega) (by omega))
  exact ⟨U,hu,hg,(congrArg value hu).trans (tint_carries v b)⟩

theorem nonzero_cup (f : Extension 3) (z : Oriented (ZMod 4)) :
    ∃ (u : Red (Mapping f) F₂ 48) (v : Red (Mapping f) F₂ 56),
      Carries (lowerMap f) (first z.geometric.toLetters) u ∧
      Carries (lowerMap f) (last z.geometric.toLetters) v ∧
      ¬ Exact (cup u.co v.co) := by
  let l := z.geometric.toLetters
  obtain ⟨u,hu,ht,eu⟩ := extended (n := 45) f (first l) true (by decide)
  obtain ⟨v,hv,_,ev⟩ := extended (n := 53) f (last l) false (by decide)
  refine ⟨u,v,eu,ev,fun h => hopf_nonzero f z ?_⟩
  exact Hopf.compare (alpha f.map) (tint true) (tint false) tint_clash (first l) (last l)
    (Cone.reducedCollar dir 3) (r := 103) rfl
    (sparse (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    u v hu hv ht h

end Barratt.Pairing

end

/-! The two Hopf factors and their primary squares. -/
noncomputable section
namespace Barratt.Pairing
open AS Based Bands Hit
open scoped unitInterval
attribute [local instance] Y_compact Y_t2 X_compact X_t2 q_compact q_t2 top_compact top_t2
  Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2


open AS.Red
attribute [local instance] circle_compact circle_t2 HP2_compact HP2_t2 Moore2_compact Moore2_t2
  upper_compact upper_t2

theorem mod_square {D : Based} {n m : ℕ} (u : Red D (ZMod 4) n) (v : Red D (ZMod 4) m)
    {w : Red D F₂ n} {z : Red D F₂ m} (hu : Matches u w) (hv : Matches v z)
    (h : SqFour w z) : SqFour (change modTwo u) (change modTwo v) := by
  have g : value (change modTwo u).co = value w.co := Null.eq_value hu
  exact ⟨h.1.congr g,((change modTwo u).square_congr w g 4).trans
    (h.2.trans (Null.eq_value hv).symm)⟩

variable (l : Oriented (ZMod 4))

theorem a_to_c : SqFour (change modTwo l.geometric.a) (change modTwo l.geometric.c) :=
  mod_square _ _ (((Matches.self l.j).smash (Matches.self l.h)).susp 18)
    (((Matches.self l.j).smash (Matches.self (pre UpperSlot.p (upperProduct l.h)))).susp 18)
    (((reduced_line l.h).smash_r (reduced_moore l.j)).susp 18)

theorem b_to_d : SqFour (change modTwo l.geometric.b).sus (change modTwo l.geometric.d).sus := by
  have e := mod_square l.geometric.b l.geometric.d
    (((Matches.self l.i).sus.smash (Matches.self l.h)).susp 18)
    (((Matches.self l.i).sus.smash (Matches.self (pre UpperSlot.p (upperProduct l.h)))).susp 18)
    (((reduced_line l.h).smash_r ((reduced_moore l.j).pre bottom).sus).susp 18)
  exact e.susp 1

theorem first_low : TrivialBelow (first l.geometric.toLetters) 4 :=
  (a_to_c l).1.smash (b_to_d l).1

theorem eighth {D E : Based} [CompactSpace D.carrier] [T2Space D.carrier]
    [CompactSpace E.carrier] [T2Space E.carrier] {i j m n : ℕ}
    {a : Red D F₂ i} {b : Red E F₂ j} {c : Red D F₂ m} {d : Red E F₂ n}
    (ac : SqFour a c) (bd : SqFour b d)
    (ga : Vanishes D.carrier F₂ (i+8)) (gb : Vanishes E.carrier F₂ (j+8)) :
    value ((a.smash b).square 8).co = value (c.smash d).co := by
  rw [Red.cartan,Finset.sum_eq_single_of_mem 4 (by decide)]
  · exact smash_value _ _ _ _ ac.2 bd.2
  intro t ht hn
  rw [Finset.mem_range] at ht
  by_cases e : t = 0
  · subst t
    exact smash_zero_r _ _ (zero_value.mpr (gb _ (b.square 8).dim (b.square 8).closed))
  by_cases f : t = 8
  · subst t
    exact smash_zero_l _ _ (zero_value.mpr (ga _ (a.square 8).dim (a.square 8).closed))
  rcases lt_or_gt_of_ne hn with h|h
  · exact smash_zero_l _ _ (ac.1 _ (by omega) h)
  · exact smash_zero_r _ _ (bd.1 _ (by omega) (by omega))

theorem first_eight :
    value ((first l.geometric.toLetters).square 8).co = value (last l.geometric.toLetters).co :=
  eighth (a_to_c l) (b_to_d l) (show Count Y 31 0 from leftCells.sizes 31).vanishes
    (show Count Q 33 0 from rightCells.sizes 33).vanishes

end Barratt.Pairing

end
