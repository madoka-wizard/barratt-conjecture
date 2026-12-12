import Barratt.Hit.Word
import Barratt.AS.Bock.Basic

/-! The projected fundamental class of Φ is nonzero, without any
homological assumptions. Hence the bacc test is one. -/
noncomputable section
namespace Barratt.AS
open CubeMap Sphere

attribute [local instance] CellMap.source_t2

theorem fundamental_visible {R : Type} [Ring R]
    (v : Red ReadCell.Target R 101) (hv : Strong (pull CellMap.characteristic.f v.co)) :
    visible v (induced I101 ReadCell.collapse (cl Relative.top)) := by
  rw [CellMap.projected,induced_cl]
  exact visible_good v CellMap.characteristic hv CellMap.good

def cell : Red ReadCell.Target (ZMod 2) 101 := (cell_class (ZMod 2)).choose

theorem cell_detects : Strong (pull CellMap.characteristic.f cell.co) :=
  (cell_class (ZMod 2)).choose_spec

theorem projected_nonzero : induced I101 ReadCell.collapse (cl Relative.top) ≠ 1 :=
  visible_ne_one (fundamental_visible cell cell_detects)

theorem top_nonzero : cl Relative.top ≠ 1 := by
  intro e
  exact projected_nonzero (by rw [e,map_one])

open Classical in
def degree (x : Group101 ReadCell.Target) : Int := if visible cell x then 1 else 0

def bacc (x : Group101 Cofiber.Top) : Int := degree (induced I101 ReadCell.collapse x)

theorem degree_chart (g : Rep I101 CellMap.Source) (h : Chart.Good g) :
    degree (induced I101 CellMap.characteristic (cl g)) = 1 :=
  if_pos (visible_good cell _ cell_detects h)

theorem bacc_top : bacc (cl Relative.top) = 1 :=
  if_pos (fundamental_visible cell cell_detects)

theorem bacc_zero : bacc 1 = 0 := by
  unfold bacc degree
  rw [map_one,if_neg (invisible_one cell)]

/-- Any system of word coordinates whose bacc row is given by the
explicit cohomology test satisfies the earlier normalization interface. -/
def normalization (source : Group101 Cofiber.Top → James.Word → Int)
    (h : ∀ a, source a James.bacc % 2 = bacc a % 2) : CellMap.Normalization source where
  degree := degree
  natural := h
  unit := fun g hg => by rw [degree_chart g hg]; decide

end Barratt.AS

namespace Barratt.Actual
open Sphere CubeMap

/-- Only the ccab row is needed. The input cochain and its normalization
have been constructed, independently of the comparison of loop spaces. -/
structure Row (j : JamesIso) (b : Bottom) where
  coeff : Group101 Relative.R → Int
  inverse : ∀ a, coeff (a⁻¹) % 2 = coeff a % 2
  projection : ∀ a, coeff (induced I101 Relative.quotient a) % 2 = test b (j.atY a)
  samelson : ∀ a, coeff (induced I101 (Relative.bracket assembly) a) % 2 = AS.bacc a % 2

theorem row_odd {j : JamesIso} {b : Bottom} (h : Row j b) (l : construction.Filling) :
    test b (j.toJames (construction.x l)) = 1 := by
  have hp := h.projection (adjointHom X (construction.x l))
  change h.coeff (Relative.project (assembly.construction.x l)) % 2 =
    test b (j.toJames (construction.x l)) at hp
  rw [← hp, Relative.cut_formula, h.inverse, h.samelson, AS.bacc_top]
  decide

theorem eight_ne_one_of_row {s : Stable} {w : Words}
    (u : Comparison s w) (j : JamesIso) (h : Row j w.bottom) :
    x ^ 8 ≠ 1 :=
  obstruction_in_X u j x projected (row_odd h filling)

theorem witness_of_row {s : Stable} {w : Words}
    (u : Comparison s w) (j : JamesIso) (h : Row j w.bottom) :
    ∃ z : HomotopyGroup.Pi 102 X.carrier X.pt, z ^ 8 ≠ 1 :=
  ⟨x,eight_ne_one_of_row u j h⟩

end Barratt.Actual

end

/-! Equality of the two presentations of the bacc cocycle, before
and after extending the last three inputs from A to Y. -/
noncomputable section
namespace Barratt.AS
open Hit Slot UpperSlot CubeMap Sphere

attribute [local instance] based_nonempty Samelson.A_compact Samelson.A_t2 Y_compact Y_t2
  top_compact top_t2 V_compact V_t2 Based.smash_compact Based.smash_t2 sphere_compact

variable {R : Type} [Ring R]

theorem parallel {D F E G E' G' : Based}
    [CompactSpace D.carrier] [T2Space D.carrier] [CompactSpace F.carrier] [T2Space F.carrier]
    [CompactSpace E.carrier] [T2Space E.carrier] [CompactSpace G.carrier] [T2Space G.carrier]
    [CompactSpace E'.carrier] [T2Space E'.carrier] [CompactSpace G'.carrier] [T2Space G'.carrier]
    {n m : ℕ} (a : D.Map E) (b : F.Map G) (c : D.Map E') (d : F.Map G')
    (u : Red E R n) (v : Red G R m) (x : Red E' R n) (y : Red G' R m)
    (hu : Null (pull a.f u.co - pull c.f x.co)) (hv : Null (pull b.f v.co - pull d.f y.co)) :
    Null (pull (CellMap.product a b).f (u.smash v).co -
          pull (CellMap.product c d).f (x.smash y).co) := by
  have h := Red.smash_restrict a b _ (CellMap.product_pair a b) u v
  have k := Red.smash_restrict c d _ (CellMap.product_pair c d) x y
  exact h.chain ((Red.smash_congr (Red.pre a u) (Red.pre c x) (Red.pre b v)
    (Red.pre d y) hu hv).chain k.flip)

variable (l : Letters R)

def ambient : Red Root R 101 := (l.b.smash l.c).smash (l.a.smash l.c)

theorem agree_left :
    Null (pull (Based.smashLeft TopA inc).f (l.b.smash l.c).co -
      pull ReadCell.leftMap.f (l.b.smash (upperC l.i l.p)).co) := by
  have a := Red.smash_restrict (copy TopA) inc (Based.smashLeft TopA inc)
    (fun _ _ => rfl) l.b l.c
  have b := Red.smash_restrict (copy TopA) project ReadCell.leftMap
    (fun _ _ => rfl) l.b (upperC l.i l.p)
  exact a.chain ((Red.smash_congr _ _ _ _ (by rw [sub_self]; exact Null.zero) l.incC).chain b.flip)

theorem agree_right :
    Null (pull (CellMap.product inc inc).f (l.a.smash l.c).co -
      pull ReadCell.rightMap.f ((lowerA l.i l.h).smash (upperC l.i l.p)).co) := by
  have a := Red.smash_restrict inc inc _ (CellMap.product_pair inc inc) l.a l.c
  have b := Red.smash_restrict (copy A) project ReadCell.rightMap (fun _ _ => rfl)
    (lowerA l.i l.h) (upperC l.i l.p)
  rw [Red.pre_copy] at b
  exact a.chain ((Red.smash_congr _ _ _ _ l.incA l.incC).chain b.flip)

theorem ambient_restrict : Null (pull into.f (ambient l).co -
    pull ReadCell.collapse.f (distinguished l.i l.h l.p).co) :=
  parallel (Based.smashLeft TopA inc) (CellMap.product inc inc) ReadCell.leftMap ReadCell.rightMap
    (l.b.smash l.c) (l.a.smash l.c) (l.b.smash (upperC l.i l.p))
    ((lowerA l.i l.h).smash (upperC l.i l.p)) (agree_left l) (agree_right l)

omit [Ring R] in
theorem pull_post {N : Type} [Nonempty N] {D E : Based}
    (f : D.Map E) (g : Rep N D) (v : Co E.carrier R) :
    pull (descend (post f g)).f v = pull (descend g).f (pull f.f v) := by
  rw [pull_pull]
  have e : ⇑(descend (post f g)).f = f.f ∘ (descend g).f := by
    funext x
    exact Quot.inductionOn x fun _ => rfl
  rw [e]

theorem ambient_strong :
    Strong (pull (descend (post into Relative.top)).f (ambient l).co) := by
  let v := distinguished l.i l.h l.p
  have hc : Strong (pull (descend (post CellMap.characteristic CellMap.fundamental)).f v.co) := by
    rw [pull_post]
    exact Red.by_homeo (D := sphere I101) CellMap.homeo (Red.pre CellMap.characteristic v)
      l.fundamental
  have e : cl (post ReadCell.collapse Relative.top) =
      cl (post CellMap.characteristic CellMap.fundamental) := CellMap.projected
  have ht := Strong.of_homotopy v.closed hc
    (descend_homotopic (g := post CellMap.characteristic CellMap.fundamental)
      (h := post ReadCell.collapse Relative.top) (Quotient.exact e.symm))
  rw [pull_post] at ht ⊢
  have hn := (ambient_restrict l).pull (descend Relative.top).f.continuous
  rw [pull_sub] at hn
  exact ht.of_null hn

end Barratt.AS

end

/-! The quotient cube is a good chart. The strong detection property
survives suspension of cubical representatives. -/
noncomputable section
namespace Barratt.AS
open CubeMap
open scoped unitInterval

theorem cube_t2 (N : Type) [Finite N] : T2Space (sphere N).carrier := by
  apply collapse_t2 (fun p => p ∈ Cube.boundary N)
  have e : {x | x ∈ Cube.boundary N} =
      ⋃ i : N, {x : N → I | x i = 0 ∨ x i = 1} := by
    ext x; simp [Cube.boundary]
  rw [e]
  apply isClosed_iUnion_of_finite
  intro i
  exact (isClosed_eq (continuous_apply i) continuous_const).union
    (isClosed_eq (continuous_apply i) continuous_const)

theorem universal_good (N : Type) [Nonempty N] : Chart.Good (N := N) universal := by
  let z : N → I := fun _ => 0
  have hz : z ∈ Cube.boundary N := ⟨Classical.arbitrary N,.inl rfl⟩
  have hb (x : N → I) : universal x = (sphere N).pt ↔ x ∈ Cube.boundary N := by
    refine ⟨fun h => ?_,fun h => universal.property x h⟩
    by_contra hn
    have e : x = z := Chart.collapse_inj (fun p => p ∈ Cube.boundary N) x z h hn
    exact hn (e.symm ▸ hz)
  refine ⟨fun p => Quot.inductionOn p (fun x => ⟨x,rfl⟩),hb,?_⟩
  intro x y he hn
  exact Chart.collapse_inj (fun p => p ∈ Cube.boundary N) x y he (fun h => hn ((hb x).mpr h))

attribute [local instance] based_nonempty sphere_compact cube_t2 Based.susp_compact Based.susp_t2

variable {N : Type} [Nonempty N] [Finite N] {D : Based}
    [CompactSpace D.carrier] [T2Space D.carrier] {R : Type} [Ring R] {n : ℕ}

theorem strong_susp (g : Rep N D) (v : Red D R n)
    (h : Strong (pull (descend g).f v.co)) (k : ℕ) :
    Strong (pull (descend (Chart.susp k g)).f (v.susp k).co) := by
  have a := Red.susp_detect (descend g) v h k
  let u := Chart.susp k (universal (N := N))
  have b : Chart.Good u := Chart.susp_good k _ (universal_good N)
  have e : Chart.susp k g = post (Based.suspMap (descend g) k) u := by
    apply GenLoop.ext
    intro z
    exact (Slot.suspended_natural (descend g) k (z ∘ Sum.inl) (universal (z ∘ Sum.inr))).symm
  rw [e,pull_post]
  exact Red.by_homeo (D := sphere (Fin k ⊕ N)) (Chart.homeo u b)
    (Red.pre _ (v.susp k)) a

end Barratt.AS

end

/-! Division of exactness by four when cohomology in the
preceding degree with coefficients modulo four vanishes. -/
noncomputable section
namespace Barratt.AS

variable {X : Type} {m n t : ℕ}

abbrev reduceZ (m : ℕ) := red (ZMod m)
def liftZ (u : Co X (ZMod m)) : Co X ℤ := fun l => (u l).val

theorem coeff_liftZ [NeZero m] (u : Co X (ZMod m)) :
    coeff (reduceZ m) (liftZ u) = u := by
  funext l
  change (((u l).val : ℤ) : ZMod m) = _
  rw [Int.cast_natCast,ZMod.natCast_zmod_val]

theorem Len.liftZ {u : Co X (ZMod m)} (h : Len n u) : Len n (AS.liftZ u) :=
  fun l hl => by simp [AS.liftZ,h _ hl]

theorem coeff_part {R S : Type} [Ring R] [Ring S] (φ : R →+* S) (u : Co X R) (n : ℕ) :
    coeff φ (part n u) = part n (coeff φ u) := by
  funext l; by_cases h : l.length = n <;> simp [part,h]

variable [TopologicalSpace X] {u v : Co X ℤ}

theorem Germ.liftZ {x : X} {a : Co X (ZMod m)} (h : Germ x a) : Germ x (AS.liftZ a) := by
  obtain ⟨S,hS,hs⟩ := h
  exact ⟨S,hS,fun l hl => by simp [AS.liftZ,hs _ hl]⟩

def ModNull (m : ℕ) (u : Co X ℤ) : Prop := Null (coeff (reduceZ m) u)

namespace ModNull

theorem of_null (h : Null u) : ModNull m u := h.coeff _

theorem sub (h : ModNull m u) (k : ModNull m v) : ModNull m (u-v) := by
  unfold ModNull
  rw [coeff_sub]; exact Null.sub h k

theorem add (h : ModNull m u) (k : ModNull m v) : ModNull m (u+v) := by
  unfold ModNull
  rw [coeff_add]; exact Null.add h k

theorem diff (h : ModNull m u) : ModNull m (d u) := by
  unfold ModNull
  rw [coeff_d]; exact Null.d h

theorem local_dvd (h : ModNull m u) (x : X) :
    ∃ S ∈ nhds x, ∀ l, (∀ y ∈ l, y ∈ S) → (m : ℤ) ∣ u l := by
  obtain ⟨S,hS,hs⟩ := h x
  exact ⟨S,hS,fun l hl => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hs l hl)⟩

theorem weaken (h : ModNull m u) (hd : n ∣ m) : ModNull n u := by
  intro x
  obtain ⟨S,hS,hs⟩ := h.local_dvd x
  exact ⟨S,hS,fun l hl => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (dvd_trans (by exact_mod_cast hd) (hs l hl))⟩

theorem mul (h : ModNull m u) (n : ℕ) : ModNull (n*m) (n • u) := by
  intro x
  obtain ⟨S,hS,hs⟩ := h.local_dvd x
  refine ⟨S,hS,fun l hl => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ?_⟩
  rw [Pi.smul_apply,nsmul_eq_mul,Nat.cast_mul]
  exact mul_dvd_mul_left _ (hs l hl)

theorem multiple (n : ℕ) (u : Co X ℤ) : ModNull n (n • u) := by
  intro x
  refine ⟨Set.univ,Filter.univ_mem,fun l _ => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ?_⟩
  rw [Pi.smul_apply,nsmul_eq_mul]
  exact dvd_mul_right _ _

theorem cancel (h : ModNull (n*m) (n • u)) (hn : n ≠ 0) : ModNull m u := by
  intro x
  obtain ⟨S,hS,hs⟩ := h.local_dvd x
  refine ⟨S,hS,fun l hl => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ?_⟩
  have he := hs l hl
  rw [Pi.smul_apply,nsmul_eq_mul,Nat.cast_mul] at he
  exact (mul_dvd_mul_iff_left (by exact_mod_cast hn : (n : ℤ) ≠ 0)).mp he

theorem factor (h : ModNull m u) : ∃ a : Co X ℤ, Null (u - m • a) := by
  refine ⟨fun l => u l / (m : ℤ),fun x => ?_⟩
  obtain ⟨S,hS,hs⟩ := h.local_dvd x
  refine ⟨S,hS,fun l hl => ?_⟩
  rw [Pi.sub_apply,Pi.smul_apply,nsmul_eq_mul,Int.mul_ediv_cancel' (hs l hl),sub_self]

end ModNull

theorem exact_divide_four [NeZero m] (hv : Vanishes X (ZMod 4) t)
    (hu : Len (t+2) u) (h : Exact (coeff (reduceZ (4*m)) (4 • u))) :
    Exact (coeff (reduceZ m) u) := by
  obtain ⟨w,hw,he⟩ := h.primitive ((hu.nsmul 4).coeff _)
  have he' : ModNull (4*m) (4 • u - d (liftZ w)) := by
    unfold ModNull; rwa [coeff_sub,coeff_d,coeff_liftZ]
  have hw' : ModNull 4 (d (liftZ w)) := by
    have e := (ModNull.multiple 4 u).sub (he'.weaken (dvd_mul_right _ m))
    rwa [sub_sub_cancel] at e
  have hc : Closed (coeff (reduceZ 4) (liftZ w)) := by
    unfold Closed; rw [← coeff_d]; exact hw'
  obtain ⟨z,hz⟩ := hv _ (hw.liftZ.coeff _) hc
  have hz' : ModNull 4 (liftZ w - d (liftZ z)) := by
    unfold ModNull; rwa [coeff_sub,coeff_d,coeff_liftZ]
  obtain ⟨a,ha⟩ := hz'.factor
  have hd := ha.d
  rw [d_sub,d_sub,d_d,sub_zero,d_nsmul] at hd
  have hf := he'.add (.of_null hd)
  rw [sub_add_sub_cancel,← smul_sub] at hf
  have hf' := hf.cancel (by decide)
  unfold ModNull at hf'
  rw [coeff_sub,coeff_d] at hf'
  exact ⟨_,hf'⟩

end Barratt.AS

end

/-! If the connecting class is zero, the input lifts to a cocycle
modulo four times the original modulus. This statement takes place
on the entire domain of the proposed extension. -/
noncomputable section
namespace Barratt.AS

open CubeMap

variable {D : Based} {m n : ℕ}

theorem Bock.lift [NeZero m] {u : Red D (ZMod m) n} {v : Co D.carrier (ZMod m)}
    (h : Bock D u.co v) (hd : m ∣ 4) (hv : Exact v) :
    ∃ a : Co D.carrier ℤ, Len (n+1) a ∧ Germ D.pt a ∧
      Closed (coeff (reduceZ (4*m)) a) ∧ Null (coeff (reduceZ m) a - u.co) := by
  obtain ⟨i,j,hi,hj,he,hu,hv'⟩ := h
  have hb : Germ D.pt v := by
    have e := (hj.coeff (red (ZMod m))).sub (hv' D.pt)
    rwa [sub_sub_cancel] at e
  obtain ⟨w,hw,hf⟩ := hv.based_primitive hb
  have hc : ModNull m (j - d (liftZ w)) := by
    unfold ModNull
    rw [coeff_sub,coeff_d,coeff_liftZ]
    exact hv'.chain hf
  let a := i - 4 • liftZ w
  have hd' : ModNull (4*m) (d a) := by
    have p := (ModNull.of_null he).add (hc.mul 4)
    rw [smul_sub,sub_add_sub_cancel,← d_nsmul,← d_sub] at p
    exact p
  have ha : Null (coeff (reduceZ m) a - u.co) := by
    have e : Null (coeff (reduceZ m) (4 • liftZ w)) :=
      (ModNull.multiple 4 (liftZ w)).weaken hd
    unfold a
    rw [coeff_sub,sub_right_comm]
    exact hu.sub e
  refine ⟨part (n+1) a,part_len _ _,(hi.sub (hw.liftZ.nsmul 4)).part _,?_,?_⟩
  · unfold Closed
    rw [← coeff_d,d_part,coeff_part]; exact (show Null _ from hd').part _
  · have e := ha.part (n+1)
    rw [part_sub,u.dim.part,← coeff_part] at e
    exact e

attribute [local instance] two_compact two_t2 cube_t2 sphere_compact

theorem cube_vanish (N : Type) [Fintype N] [Nonempty N] (R : Type) [AddCommGroup R]
    (k : ℕ) (size : Fintype.card N = k+1) (le : n ≤ k) :
    Vanishes (sphere N).carrier R n := by
  letI := two.sus_compact
  letI := two.sus_t2
  letI := two.sus.susp_t2 k
  let e : N ≃ Fin k ⊕ Unit := Fintype.equivOfCardEq (by simp [size])
  let p := charts e (universal_good N) (Chart.susp_good k _ loop2_good)
  have he (j : ℕ) : two.sus.susp j = two.susp (j+1) := by
    induction j with
    | zero => rfl
    | succ k ih => exact congrArg Based.sus ih
  apply Vanishes.homeo _ p
  rw [he]
  exact susp_vanish two_collar _ (Nat.lt_succ_of_le le)

end Barratt.AS

end

/-! A natural obstruction on an arbitrary pointed target. A null
extension along degree 4r forces r times the bottom restriction to
vanish if the connecting class vanishes upstairs. -/
noncomputable section
namespace Barratt.AS

open CubeMap
attribute [local instance] cube_t2 sphere_compact

variable {N : Type} [Nonempty N] [DecidableEq N] {D : Based} {m n : ℕ}

def degreeMap (i : N) (k : ℕ) : (sphere N).Map (sphere N) :=
  descend (repeatDouble i k universal)

omit [DecidableEq N] in
theorem descend_id : ⇑(descend (N := N) universal).f = id := by
  funext x; exact Quot.inductionOn x (fun _ => rfl)

theorem Red.repeat_exact [Finite N] {R : Type} [Ring R]
    (v : Red (sphere N) R n) (i : N) (k : ℕ)
    (h : Exact (pull (degreeMap i k).f v.co)) : Exact ((2^k : ℕ) • v.co) := by
  have he : reading v (cl (repeatDouble i k universal)) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr h
  rw [cl_repeat,reading_pow] at he
  change (2^k : ℕ) • (QuotientAddGroup.mk' _ (onCube v universal)) = 0 at he
  rw [← map_nsmul,onCube,descend_id,show pull id v.co = v.co from by
    funext l; simp [pull]] at he
  exact (QuotientAddGroup.eq_zero_iff _).mp he

theorem Bock.force [Fintype N] [NeZero m] {u : Red D (ZMod m) (n+1)}
    {v : Co D.carrier (ZMod m)} (h : Bock D u.co v)
    (f : (sphere N).Map D) (i : N) (k r : ℕ) (size : Fintype.card N = n+1)
    (mult : 2^k = 4*r) (hd : m ∣ 4)
    (z : D.carrier)
    (hf : (f.f.comp (degreeMap i k).f).Homotopic (ContinuousMap.const _ z))
    (hv : Exact v) : Exact (r • AS.pull f.f u.co) := by
  obtain ⟨a,ha,hb,hc,he⟩ := h.lift hd hv
  let c : Red D (ZMod (4*m)) (n+1) := ⟨coeff (reduceZ _) a,ha.coeff _,hc,hb.coeff _⟩
  have et : Exact (AS.pull (degreeMap i k).f (Red.pre f c).co) := by
    change Exact (AS.pull (degreeMap i k).f (AS.pull f.f c.co))
    rw [pull_pull]
    exact (hc.homotopy_iff hf).mpr (hc.constant _)
  have e := (Red.pre f c).repeat_exact i k et
  rw [mult,mul_smul] at e
  have hl : Exact (coeff (reduceZ (4*m)) (4 • r • AS.pull f.f a)) := by
    rw [coeff_nsmul,coeff_nsmul,coeff_pull]; exact e
  have hq := exact_divide_four (cube_vanish N (ZMod 4) n size le_rfl)
    ((ha.pull f.f).nsmul r) hl
  have hp := (he.pull f.f.continuous).nsmul r
  rw [pull_sub,smul_sub] at hp
  rw [coeff_nsmul,coeff_pull] at hq
  exact hp.exact.iff_of_sub.mp hq

end Barratt.AS

end
