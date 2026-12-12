import Barratt.AS.Bock.Row
import Barratt.AS.BlockSwap

/-! The top cohomology class forced by a null multiple of the
constructed element. We use its inverse so that the bottom reading
has the positive orientation of suspendedTop. -/
noncomputable section
namespace Barratt.AS

theorem Exact.nsmul {X R : Type} [TopologicalSpace X] [Ring R] {u : Co X R}
    (h : Exact u) (n : ℕ) : Exact (n • u) := by
  obtain ⟨v,hv⟩ := h
  refine ⟨n • v,?_⟩
  rw [d_nsmul,← smul_sub]; exact hv.nsmul _

end Barratt.AS

namespace Barratt.Hit
open AS Sphere CubeMap Actual
open scoped unitInterval
attribute [local instance] top_compact top_t2 Y_compact Y_t2
  Based.smash_compact Based.smash_t2

abbrev Moore (k : ℕ) := moore dir k
abbrev Over (k : ℕ) := Window.Domain Ix dir k

def restrict {k : ℕ} (f : (Moore k).Map (loops X)) : Rep I101 (loops X) :=
  post (Based.thenMap (lower dir k) f) universal

structure Extension (k : ℕ) where
  map : (Moore k).Map (loops X)
  lower : cl (restrict map) = adjointHom X x⁻¹

variable {k : ℕ}

theorem extend (h : x ^ (2^k) = 1) : Nonempty (Extension k) := by
  obtain ⟨g,hg⟩ : ∃ g : Rep I101 (loops X), cl g = adjointHom X x⁻¹ :=
    Quotient.exists_rep _
  have he : cl g ^ (2^k) = 1 := by rw [hg,← map_pow,inv_pow,h,inv_one,map_one]
  obtain ⟨e⟩ := (extension_iff dir k g).mpr he
  refine ⟨e.map,?_⟩
  have hr : restrict e.map = g := GenLoop.ext _ _ fun z => e.onBottom (universal z)
  rw [hr,hg]

namespace Extension

variable (f : Extension k)

def viewMap : (Moore k).Map Output :=
  Based.thenMap (Based.thenMap f.map Relative.quotient) test

def window : Window Ix (Moore k) Goal where
  eval := ⟨fun p => shift.f (f.viewMap.f p.2 (undo p.1)),by
    exact shift.f.continuous.comp ((continuous_subtype_val.comp
      (f.viewMap.f.continuous.comp continuous_snd)).eval (continuous_undo.comp continuous_fst))⟩
  side := fun t h p => (congrArg shift.f ((f.viewMap.f p).property _ (undo_end t h))).trans shift.base
  point := by
    intro t
    change shift.f (f.viewMap.f (Moore k).pt (undo t)) = _
    rw [f.viewMap.base]; exact shift.base

theorem bottom : cl f.window.bottom = cl suspendedTop := by
  change scanHom I101 (induced I101 test
    (induced I101 Relative.quotient (cl (restrict f.map)))) = _
  rw [f.lower]
  change detect x⁻¹ = _
  rw [map_inv,x,detect_formula,inv_inv]

variable {m : ℕ} [NeZero m] (l : Oriented (ZMod m))

def measure {n : ℕ} (z : Red Root (ZMod m) n) :=
  pull f.window.run.f (z.susp 4).co

def defect := f.measure l.ccbb - f.measure l.dcab - f.measure l.cdab

theorem forced (r : ℕ) (mult : 2^k = 4*r) (hd : m ∣ 4) (hr : ¬ m ∣ r) :
    ¬ Exact (f.defect l) := by
  intro h
  have he := f.window.force (u := sensor l.toLetters) l.on_sensor r
    (by simp [Ix]) mult hd h
  have e := (onCube_congr (sensor l.toLetters) f.bottom).nsmul r
  rw [smul_sub] at e
  exact hr ((signal l.toLetters).divides (Red.pre (descend suspendedTop)
    (sensor l.toLetters)).base r (e.iff_of_sub.mp he))

theorem four (e : Extension 2) : ¬ Exact (e.defect Oriented.mod2) :=
  e.forced _ 1 rfl (by decide) (by decide)

theorem eight (e : Extension 3) : ¬ Exact (e.defect Oriented.mod4) :=
  e.forced _ 2 rfl (by decide) (by decide)

end Extension
end Barratt.Hit

end

/-! Gathering four meridians without pinching any letter.
The ordinary test factors through this symmetric target. -/
noncomputable section
namespace Barratt.Hit
open AS Slot Balanced Topology Function
open scoped unitInterval

abbrev Full := Four Y Y Y Y
abbrev Wide := Full.susp 4
abbrev Slots := Ix → Y.carrier

attribute [local instance] Y_compact Y_t2 X_compact X_t2 Based.smash_compact Based.smash_t2
  Based.susp_compact Based.susp_t2

def packet : C(Slots,Full.carrier) :=
  ⟨fun y => pack Y Y Y Y (y 0,y 1,y 2,y 3),by fun_prop⟩

theorem packet_base (y : Slots) : packet y = Full.pt ↔ ∃ i, y i = Y.pt := by
  constructor
  · intro h
    change pack Y Y Y Y (y 0,y 1,y 2,y 3) = pack Y Y Y Y (Y.pt,Y.pt,Y.pt,Y.pt) at h
    rcases pack_eq h with e|e
    · exact ⟨0,congrArg Prod.fst e⟩
    · rcases e.1 with h|h|h|h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
      · exact ⟨3,h⟩
  · rintro ⟨i,hi⟩
    apply pack_base (A := Y) (B := Y) (C := Y) (D := Y) (y 0,y 1,y 2,y 3)
    fin_cases i
    · exact .inl hi
    · exact .inr (.inl hi)
    · exact .inr (.inr (.inl hi))
    · exact .inr (.inr (.inr hi))

theorem packet_collapse : Collapse packet Full.pt where
  onto z := by
    obtain ⟨⟨a,b,c,d⟩,rfl⟩ := pack_surjective Y Y Y Y z
    exact ⟨vec a b c d,rfl⟩
  off x y h := by
    change pack Y Y Y Y (x 0,x 1,x 2,x 3) = pack Y Y Y Y (y 0,y 1,y 2,y 3) at h
    rcases pack_eq h with e|e
    · right
      simp only [Prod.mk.injEq] at e
      funext i
      fin_cases i
      · exact e.1
      · exact e.2.1
      · exact e.2.2.1
      · exact e.2.2.2
    · exact .inl (pack_base _ e.1)

def reorder (e : Equiv.Perm Ix) : Full.Map Full :=
  packet_collapse.descendMap (D := Full) (E := Full)
    ⟨fun x => packet (x ∘ e.symm),by
      exact packet.continuous.comp (continuous_pi fun _ => continuous_apply _)⟩
    (by
      intro x hx
      obtain ⟨i,hi⟩ := (packet_base _).mp hx
      exact (packet_base _).mpr ⟨e i,by simp [hi]⟩)

theorem reorder_packet (e : Equiv.Perm Ix) (y : Slots) :
    (reorder e).f (packet y) = packet (y ∘ e.symm) := Collapse.descendMap_apply _ _ _ _

def suppress : Full.Map Root :=
  CellMap.product (Based.smashRight q Y) (copy (Y.smash Y))

def scatter : C(Times × Slots,Tuple) :=
  ⟨fun z i => Y.meridian (z.1 i,z.2 i),by fun_prop⟩

theorem scatter_onto : Surjective scatter := by
  intro z
  choose g hg using fun i => (sus_collapse Y).onto (z i)
  exact ⟨(fun i => (g i).1,fun i => (g i).2),funext fun i => hg i⟩

def wrap : C(Times × Slots,Wide.carrier) :=
  ⟨fun z => suspended Full 4 (z.1,packet z.2),by fun_prop⟩

theorem wrap_base (z : Times × Slots) (i : Ix) (h : scatter z i = X.pt) :
    wrap z = Wide.pt := by
  change suspended Full 4 (z.1,packet z.2) = _
  rcases (Y.meridian_eq_base_iff _ _).mp h with h|h|h
  · exact suspended_boundary _ _ _ ⟨i,.inl h⟩ _
  · exact suspended_boundary _ _ _ ⟨i,.inr h⟩ _
  · rw [(packet_base _).mpr ⟨i,h⟩,suspended_base]

theorem wrap_respects (z w : Times × Slots) (h : scatter z = scatter w) :
    wrap z = wrap w := by
  by_cases e : ∃ i, scatter z i = X.pt
  · obtain ⟨i,hi⟩ := e
    exact (wrap_base _ _ hi).trans (wrap_base w i ((congrFun h i).symm.trans hi)).symm
  have he (i : Ix) : (z.1 i,z.2 i) = (w.1 i,w.2 i) :=
    ((sus_collapse Y).off _ _ (congrFun h i)).resolve_left fun a => e ⟨i,a⟩
  exact congrArg wrap (Prod.ext (funext fun i => (Prod.mk.inj (he i)).1)
    (funext fun i => (Prod.mk.inj (he i)).2))

def display : C(Tuple,Wide.carrier) :=
  ⟨wrap ∘ surjInv scatter_onto,by
    apply (IsQuotientMap.of_surjective_continuous scatter_onto scatter.continuous).continuous_iff.mpr
    exact wrap.continuous.congr fun z => wrap_respects _ _ (surjInv_eq scatter_onto _).symm⟩

theorem display_apply (z : Times × Slots) : display (scatter z) = wrap z :=
  wrap_respects _ _ (surjInv_eq scatter_onto _)

theorem display_zero (z : Tuple) (i : Ix) (h : z i = X.pt) : display z = Wide.pt := by
  obtain ⟨w,rfl⟩ := scatter_onto z
  rw [display_apply]; exact wrap_base w _ h

theorem display_pinch (z : Tuple) :
    (Based.suspMap suppress 4).f (display z) = shift.f (join z) := by
  obtain ⟨⟨t,y⟩,rfl⟩ := scatter_onto z
  rw [display_apply]
  change (Based.suspMap suppress 4).f (suspended Full 4 (t,packet y)) = _
  rw [suspended_natural]
  exact (gather_pick (t,q.f (y 0),y 1,y 2,y 3)).symm

theorem display_reorder (e : Equiv.Perm Ix) (z : Tuple) :
    (Frame.permute Full e⁻¹).f ((Based.suspMap (reorder e) 4).f (display z)) =
      display (z ∘ e.symm) := by
  obtain ⟨⟨t,y⟩,rfl⟩ := scatter_onto z
  rw [display_apply]
  change (Frame.permute Full e⁻¹).f ((Based.suspMap (reorder e) 4).f
    (suspended Full 4 (t,packet y))) = display (scatter (t ∘ e.symm,y ∘ e.symm))
  rw [suspended_natural,reorder_packet,Frame.permute_time,display_apply]
  rfl

end Barratt.Hit

end

/-! Four labelled disjoint supports. A second suspension direction
allows the first four bands to be permuted through disjoint supports. -/
noncomputable section
namespace Barratt.Hit
open AS Bands Topology Function
open scoped unitInterval
attribute [local instance] Y_compact Y_t2 Based.sus_t2 X_compact X_t2

structure Strips where
  atX : Ix → X.Map X
  disjoint : ∀ i j, i ≠ j → ∀ x, (atX i).f x = X.pt ∨ (atX j).f x = X.pt

namespace Strips

def initial (e : Equiv.Perm Ix) : Strips :=
  ⟨fun i => view (e i),fun _ _ h x => view_disjoint (e.injective.ne h) x⟩

def outer : Strips :=
  ⟨fun i => band Y i 1,fun _ _ h x => Bands.disjoint Y h x⟩

def inner (i : Ix) (s : I) := Based.susMap (band Z i s)

theorem inner_cont (i : Ix) :
    Continuous (fun z : I × X.carrier => (inner i z.1).f z.2) := by
  have he := (isProperMap_id (X := I)).prodMap Y.meridian.continuous.isProperMap
  have q := he.isClosedMap.isQuotientMap he.continuous
    (surjective_id.prodMap (sus_collapse Y).onto)
  apply q.continuous_iff.mpr
  change Continuous (fun z : I × (I × Y.carrier) =>
    Y.meridian (z.2.1,(band Z i z.1).f z.2.2))
  fun_prop

theorem inner_zero (i : Ix) (x : X.carrier) : (inner i 0).f x = x := by
  obtain ⟨⟨t,y⟩,rfl⟩ := (sus_collapse Y).onto x
  change Y.meridian (t,(band Z i 0).f y) = _
  rw [start]

def first (e : Equiv.Perm Ix) (s : I) : Strips where
  atX i := Based.thenMap (view (e i)) (band Y i s)
  disjoint := by
    intro i j h x
    rcases (initial e).disjoint i j h x with a|a
    · exact .inl ((congrArg (band Y i s).f a).trans (band Y i s).base)
    · exact .inr ((congrArg (band Y j s).f a).trans (band Y j s).base)

def second (e : Equiv.Perm Ix) (s : I) : Strips where
  atX i := Based.thenMap (band Y i 1) (inner (e i) s)
  disjoint := by
    intro i j h x
    rcases outer.disjoint i j h x with a|a
    · exact .inl ((congrArg (inner (e i) s).f a).trans (inner (e i) s).base)
    · exact .inr ((congrArg (inner (e j) s).f a).trans (inner (e j) s).base)

theorem ext {b c : Strips} (e : ∀ i x, (b.atX i).f x = (c.atX i).f x) : b = c := by
  obtain ⟨b,hb⟩ := b
  obtain ⟨c,hc⟩ := c
  have he : b = c := by
    funext i
    have h : (b i).f = (c i).f := ContinuousMap.ext (e i)
    cases h₁ : b i with | mk f a =>
      cases h₂ : c i with | mk g b =>
        rw [h₁,h₂] at h; cases h; rfl
  subst c; rfl

theorem first_zero (e : Equiv.Perm Ix) : first e 0 = initial e :=
  ext fun i _ => start Y i _

theorem second_zero (e : Equiv.Perm Ix) : second e 0 = outer :=
  ext fun i _ => inner_zero (e i) _

theorem middle (e : Equiv.Perm Ix) : first e 1 = second e 1 :=
  ext fun i x => (natural (band Z (e i) 1) i 1 x).symm

def Vary (v : I → Strips) :=
  ∀ i : Ix, Continuous (fun z : I × X.carrier => ((v z.1).atX i).f z.2)

theorem first_vary (e : Equiv.Perm Ix) : Vary (first e) := by
  intro i
  change Continuous (fun z : I × X.carrier => (band Y i z.1).f ((view (e i)).f z.2))
  fun_prop

theorem second_vary (e : Equiv.Perm Ix) : Vary (second e) := by
  intro i
  exact (inner_cont (e i)).comp
    (continuous_fst.prodMk ((band Y i 1).f.continuous.comp continuous_snd))

end Strips
end Barratt.Hit

end
