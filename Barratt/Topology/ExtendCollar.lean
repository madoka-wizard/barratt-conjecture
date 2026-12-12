import Barratt.Topology.Smash
import Mathlib.Topology.Order.ProjIcc

/-!
A piece of neighborhood deformation data. The function can vanish away
from the chosen subset. What matters for cutting paths is that its value
is one whenever the terminal map has not reached that subset.
-/
noncomputable section
namespace Barratt
open scoped unitInterval

structure Collar (E : Type) [TopologicalSpace E] (S : E → Prop) where
  cut : C(E,I)
  move : C(E × I,E)
  start : ∀ x, move (x,0) = x
  zero : ∀ x, S x → cut x = 0
  fixed : ∀ x, S x → ∀ t, move (x,t) = x
  final : ∀ x, cut x ≠ 1 → S (move (x,1))

abbrev PointCollar (D : Based) := Collar D.carrier (· = D.pt)

namespace Collar

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
  {S : E → Prop} {T : F → Prop}

/-- Strict compatibility is used for the inclusion of the bottom
of the Moore space into its mapping cone. -/
structure Respects (c : Collar E S) (d : Collar F T) (f : E → F) : Prop where
  cut : ∀ x, d.cut (f x) = c.cut x
  move : ∀ x s, d.move (f x,s) = f (c.move (x,s))


/-- Map a product deformation to the quotient by its two marked axes. -/
def cross (c : Collar E S) (d : Collar F T)
    (e : E) (he : S e) (f : F) (P : E × F → Prop)
    (hp : ∀ z, P z ↔ S z.1 ∨ T z.2) :
    PointCollar (Based.collapse ⟨E × F,(e,f)⟩ P) := by
  let A := Based.collapse ⟨E × F,(e,f)⟩ P
  let v : C(E × F,I) := ⟨fun p => c.cut p.1 * d.cut p.2, by fun_prop⟩
  let q : C(E × F,A.carrier) := ⟨Quot.mk _, continuous_quot_mk⟩
  let H : C((E × F) × I,A.carrier) :=
    ⟨fun p => q (c.move (p.1.1,p.2),d.move (p.1.2,p.2)), by fun_prop⟩
  have side (p : E × F) (h : S p.1 ∨ T p.2) : v p = 0 := by
    change c.cut p.1 * d.cut p.2 = 0
    rcases h with h | h
    · rw [c.zero _ h,zero_mul]
    · rw [d.zero _ h,mul_zero]
  have ends (p : E × F) (h : S p.1 ∨ T p.2) (s : I) : H.curry p s = A.pt := by
    refine Quot.sound ⟨(hp _).mpr ?_,(hp _).mpr (.inl he)⟩
    change S (c.move (p.1,s)) ∨ T (d.move (p.2,s))
    rcases h with h | h
    · rw [c.fixed _ h]; exact .inl h
    · rw [d.fixed _ h]; exact .inr h
  let V : C(A.carrier,I) :=
    ⟨Quot.lift v (fun a b h => (side a ((hp a).mp h.1)).trans (side b ((hp b).mp h.2)).symm),
      continuous_quot_lift _ v.continuous⟩
  let L : C(A.carrier,C(I,A.carrier)) :=
    ⟨Quot.lift H.curry (fun a b h => ContinuousMap.ext fun s =>
      (ends a ((hp a).mp h.1) s).trans (ends b ((hp b).mp h.2) s).symm),continuous_quot_lift _ H.curry.continuous⟩
  refine { cut := V, move := L.uncurry, start := ?_, zero := ?_, fixed := ?_, final := ?_ }
  · intro x
    refine Quot.inductionOn x ?_
    intro z
    change q (c.move (z.1,0),d.move (z.2,0)) = q z
    rw [c.start,d.start]
  · rintro x rfl
    exact side (e,f) (.inl he)
  · rintro x rfl s
    exact ends (e,f) (.inl he) s
  · intro x
    refine Quot.inductionOn x ?_
    intro z h
    change c.cut z.1 * d.cut z.2 ≠ 1 at h
    refine Quot.sound ⟨(hp _).mpr ?_,(hp _).mpr (.inl he)⟩
    change S (c.move (z.1,1)) ∨ T (d.move (z.2,1))
    by_cases hc : c.cut z.1 = 1
    · rw [hc,one_mul] at h
      exact .inr (d.final _ h)
    · exact .inl (c.final _ hc)

def intervalCut : C(I,I) :=
  ⟨fun t => Set.projIcc 0 1 zero_le_one (4 * min (t:ℝ) (1-t)),by fun_prop⟩

def expand : C(I × I,I) :=
  ⟨fun p => Set.projIcc 0 1 zero_le_one
    ((1+(p.2:ℝ))*p.1 - (p.2:ℝ)/2), by fun_prop⟩

@[simp] theorem expand_zero (t : I) : expand (t,0) = t := by simp [expand]
@[simp] theorem expand_left (s : I) : expand (0,s) = 0 := by
  apply Set.projIcc_of_le_left zero_le_one
  change (1+(s:ℝ))*0 - s/2 ≤ 0
  linarith [s.property.1]
@[simp] theorem expand_right (s : I) : expand (1,s) = 1 := by
  apply Set.projIcc_of_right_le zero_le_one
  change 1 ≤ (1+(s:ℝ))*1 - s/2
  linarith [s.property.1]

theorem expand_left_end (t : I) (h : (t:ℝ) ≤ 1/4) : expand (t,1) = 0 := by
  apply Set.projIcc_of_le_left zero_le_one
  change (1+(1:ℝ))*t - 1/2 ≤ 0
  linarith

theorem expand_right_end (t : I) (h : 3/4 ≤ (t:ℝ)) : expand (t,1) = 1 := by
  apply Set.projIcc_of_right_le zero_le_one
  change 1 ≤ (1+(1:ℝ))*t - 1/2
  linarith

def interval : Collar I (fun t => t = 0 ∨ t = 1) where
  cut := intervalCut
  move := expand
  start := expand_zero
  zero := by rintro x (rfl | rfl) <;> simp [intervalCut]
  fixed := by rintro x (rfl | rfl) s <;> simp
  final t h := by
    by_cases hi : (t:ℝ) ≤ 1/4
    · exact .inl (expand_left_end _ hi)
    by_cases hj : 3/4 ≤ (t:ℝ)
    · exact .inr (expand_right_end _ hj)
    exact (h (Set.projIcc_of_right_le zero_le_one (show 1 ≤ 4 * min (t:ℝ) (1-t) by
      rcases le_total (t:ℝ) (1-t) with hh|hh
      · rw [min_eq_left hh]; linarith
      · rw [min_eq_right hh]; linarith))).elim

variable {A B D : Based}

def smash (c : PointCollar A) (d : PointCollar B) : PointCollar (A.smash B) :=
  c.cross d A.pt rfl B.pt (fun p => p.1 = A.pt ∨ p.2 = B.pt) (fun _ => Iff.rfl)

def sus (c : PointCollar A) : PointCollar A.sus :=
  interval.cross c 0 (.inl rfl) A.pt (fun p => p.1 = 0 ∨ p.1 = 1 ∨ p.2 = A.pt)
    (fun _ => or_assoc.symm)

def susp (c : PointCollar A) : (n : Nat) → PointCollar (A.susp n)
  | 0 => c
  | n+1 => (susp c n).sus

theorem Respects.smashRight {c : PointCollar A} {d : PointCollar B} {u : A.Map B}
    (h : Respects c d u.f) (z : PointCollar D) :
    Respects (c.smash z) (d.smash z) (Based.smashRight u D).f := by
  constructor
  · intro x
    exact Quot.inductionOn x fun p => congrArg (· * z.cut p.2) (h.cut p.1)
  · intro x
    exact Quot.inductionOn x fun p t =>
      congrArg (fun y => B.pair D (y,z.move (p.2,t))) (h.move p.1 t)

theorem Respects.susMap {c : PointCollar A} {d : PointCollar B} {u : A.Map B}
    (h : Respects c d u.f) : Respects c.sus d.sus (Based.susMap u).f := by
  constructor
  · intro x
    exact Quot.inductionOn x fun p => congrArg (interval.cut p.1 * ·) (h.cut p.2)
  · intro x
    exact Quot.inductionOn x fun p t =>
      congrArg (fun y => B.meridian (expand (p.1,t),y)) (h.move p.2 t)

theorem Respects.suspMap {c : PointCollar A} {d : PointCollar B} {u : A.Map B}
    (h : Respects c d u.f) (n : Nat) :
    Respects (c.susp n) (d.susp n) (Based.suspMap u n).f := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.susMap (u := Based.suspMap u n)

end Collar
end Barratt

end

/-! Composition of two neighborhood deformations. The first stage moves
a neighborhood of an embedded subspace onto it. On a smaller neighborhood
apply the second deformation, with its time tapering continuously to zero. -/
noncomputable section
namespace Barratt.Collar
open scoped unitInterval
open Topology Function

def join {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    (p q : C(E × I,F)) (h : ∀ x, p (x,1) = q (x,0)) : C(E × I,F) :=
  ⟨fun z => if (z.2:ℝ) ≤ 1/2 then p (z.1,Set.projIcc 0 1 zero_le_one (2*z.2))
            else q (z.1,Set.projIcc 0 1 zero_le_one (2*z.2-1)), by
    refine continuous_if_le (by fun_prop) continuous_const
      (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)) ?_
    intro z hz
    rw [Set.projIcc_of_right_le zero_le_one (show 1 ≤ 2*(z.2:ℝ) by linarith),
      Set.projIcc_of_le_left zero_le_one (show 2*(z.2:ℝ)-1 ≤ 0 by linarith)]
    exact h _⟩

@[simp] theorem join_zero {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    (p q : C(E × I,F)) (h) (x : E) : join p q h (x,0) = p (x,0) := by
  simp [join]

@[simp] theorem join_one {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    (p q : C(E × I,F)) (h) (x : E) : join p q h (x,1) = q (x,1) := by
  norm_num [join]

variable {A B : Based}

def pad (c : PointCollar A) : PointCollar A where
  cut := c.cut
  move := join ⟨Prod.fst,continuous_fst⟩ c.move fun x => (c.start x).symm
  start := by simp
  zero := c.zero
  fixed := by
    intro x h s
    simp only [join,ContinuousMap.coe_mk]
    split
    · rfl
    · exact c.fixed x h _
  final := by intro x h; rw [join_one]; exact c.final _ h

variable (i : A.Map B) (r : Collar B.carrier (Set.range i.f))
  (hi : IsEmbedding i.f) (c : PointCollar A)

private def read (x : B.carrier) : A.carrier :=
  letI : Nonempty A.carrier := ⟨A.pt⟩
  invFun i.f (r.move (x,1))

private theorem read_spec (x : B.carrier) (h : (r.cut x : ℝ) ≤ 1/2) :
    i.f (read i r x) = r.move (x,1) := by
  letI : Nonempty A.carrier := ⟨A.pt⟩
  apply invFun_eq
  exact r.final _ (fun he => by rw [he] at h; norm_num at h)

include hi in
private theorem read_cont : ContinuousOn (read i r) {x | (r.cut x : ℝ) ≤ 1/2} := by
  rw [hi.continuousOn_iff]
  exact ((show Continuous fun x => r.move (x,1) by fun_prop).continuousOn).congr
    fun x hx => read_spec i r x hx

include hi in
private theorem read_on (x : A.carrier) : read i r (i.f x) = x := by
  apply hi.injective
  rw [read_spec i r _ (by rw [r.zero _ ⟨x,rfl⟩]; norm_num), r.fixed _ ⟨x,rfl⟩]

private def boost : C(I,I) :=
  ⟨fun t => Set.projIcc 0 1 zero_le_one (4 * (t:ℝ)),by fun_prop⟩
private def taper : C(I,I) :=
  ⟨fun t => Set.projIcc 0 1 zero_le_one (2 - 4 * (t:ℝ)),by fun_prop⟩

private theorem boost_large (t : I) (h : 1/4 ≤ (t:ℝ)) : boost t = 1 :=
  Set.projIcc_of_right_le zero_le_one (by linarith)
private theorem taper_small (t : I) (h : (t:ℝ) ≤ 1/4) : taper t = 1 :=
  Set.projIcc_of_right_le zero_le_one (by linarith)
private theorem taper_large (t : I) (h : 1/2 ≤ (t:ℝ)) : taper t = 0 :=
  Set.projIcc_of_le_left zero_le_one (by linarith)

private def width (hi : IsEmbedding i.f) (c : PointCollar A) : C(B.carrier,I) :=
  ⟨fun x => if (r.cut x : ℝ) ≤ 1/2 then max (boost (r.cut x)) (c.cut (read i r x))
    else 1, by
    apply continuous_if_le (by fun_prop) continuous_const
    · exact ((boost.continuous.comp r.cut.continuous).continuousOn).sup
        (c.cut.continuous.comp_continuousOn (read_cont i r hi))
    · exact continuousOn_const
    · intro x hx
      rw [boost_large _ (by linarith),max_eq_left (show c.cut (read i r x) ≤ 1 from (c.cut _).property.2)]⟩

private def second (hi : IsEmbedding i.f) (c : PointCollar A) : C(B.carrier × I,B.carrier) :=
  ⟨fun p => if (r.cut p.1 : ℝ) ≤ 1/2
    then i.f (c.move (read i r p.1,p.2 * taper (r.cut p.1))) else r.move (p.1,1), by
    apply continuous_if_le (by fun_prop) continuous_const
    · have h : ContinuousOn (fun p : B.carrier × I => read i r p.1)
          {p | (r.cut p.1 : ℝ) ≤ 1/2} :=
        (read_cont i r hi).comp continuous_fst.continuousOn (fun _ hx => hx)
      exact i.f.continuous.comp_continuousOn (c.move.continuous.comp_continuousOn
        (h.prodMk (Continuous.continuousOn (by fun_prop))))
    · exact Continuous.continuousOn (by fun_prop)
    · intro p hp
      rw [taper_large _ hp.ge,mul_zero,c.start,read_spec _ _ _ hp.le]⟩

private theorem on_second (x : A.carrier) (s : I) :
    second i r hi c (i.f x,s) = i.f (c.move (x,s)) := by
  simp only [second, ContinuousMap.coe_mk, r.zero _ ⟨x,rfl⟩,read_on _ _ hi,
    taper_small 0 (by norm_num),mul_one]
  norm_num

private theorem joint (x : B.carrier) : r.move (x,1) = second i r hi c (x,0) := by
  simp only [second,ContinuousMap.coe_mk,zero_mul,c.start]
  split
  · exact (read_spec i r _ ‹_›).symm
  · rfl

private theorem on_width (x : A.carrier) : width i r hi c (i.f x) = c.cut x := by
  simp only [width,ContinuousMap.coe_mk,r.zero _ ⟨x,rfl⟩, read_on _ _ hi]
  have hz : boost 0 = 0 := by simp [boost]
  rw [hz,max_eq_right (show 0 ≤ c.cut x from (c.cut _).property.1)]
  norm_num

def extend (hi : IsEmbedding i.f) (c : PointCollar A) : PointCollar B where
  cut := width i r hi c
  move := join r.move (second i r hi c) (joint i r hi c)
  start := fun x => (join_zero _ _ _ x).trans (r.start x)
  zero := by
    rintro x rfl
    rw [← i.base,on_width,c.zero _ rfl]
  fixed := by
    rintro x rfl t
    rw [← i.base]
    simp only [join,ContinuousMap.coe_mk]
    split
    · exact r.fixed _ ⟨_,rfl⟩ _
    · rw [on_second,c.fixed _ rfl]
  final := by
    intro x hx
    rw [join_one]
    simp only [width,ContinuousMap.coe_mk] at hx
    simp only [second,ContinuousMap.coe_mk]
    split
    · have h := ‹(r.cut x : ℝ) ≤ 1/2›
      rw [if_pos h] at hx
      have hsmall : (r.cut x : ℝ) ≤ 1/4 := by
        by_contra! h'
        exact hx (by rw [boost_large _ h'.le,max_eq_left (show c.cut (read i r x) ≤ 1 from (c.cut _).property.2)])
      have hc : c.cut (read i r x) ≠ 1 := fun e => hx (by
        rw [e,max_eq_right (show boost (r.cut x) ≤ 1 from (boost _).property.2)])
      rw [taper_small _ hsmall,mul_one,c.final _ hc,i.base]
    · simp_all

theorem respects_extend : Respects (pad c) (extend i r hi c) i.f where
  cut := on_width i r hi c
  move := by
    intro x s
    simp only [extend, pad, join,ContinuousMap.coe_mk]
    split
    · exact r.fixed _ ⟨_,rfl⟩ _
    · rw [on_second]

end Barratt.Collar

end
