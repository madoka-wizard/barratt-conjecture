import Barratt.Pairing.Paint
import Barratt.Hit.Odd
import Barratt.AS.Hopf

/-! The two rotating pairs with the internal chronological cut. -/
noncomputable section
namespace Barratt.Pairing
open AS Based Bands Hit
open scoped unitInterval
attribute [local instance] Y_compact Y_t2 X_compact X_t2 q_compact q_t2 top_compact top_t2
  Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2


abbrev Double := Big.smash Big
variable {P : Based} (f : P.Map (loops X))

def passPair (s : I) (t : Times) (p : P.carrier) : Double.carrier :=
  if t 2 ≤ t 1 then
    Big.pair Big (paint f true s (t 0) (t 1) p,paint f false s (t 3) (t 2) p)
  else Double.pt

theorem passPair_cont :
    Continuous (fun z : I × Times × P.carrier => passPair f z.1 z.2.1 z.2.2) := by
  unfold passPair
  refine continuous_if_le (by fun_prop) (by fun_prop) ?_
    continuous_const.continuousOn ?_
  · apply Continuous.continuousOn
    apply (Big.pair Big).continuous.comp
    unfold paint
    fun_prop
  · intro z hz
    change z.2.1 2 = z.2.1 1 at hz
    rw [hz]
    exact (Big.smash_eq_base_iff Big _ _).mpr (paint_clash f _ _ _ _ _)

theorem passPair_dead (s : I) (t : Times) (p : P.carrier)
    (h : t ∈ Cube.boundary Ix ∨ p = P.pt) : passPair f s t p = Double.pt := by
  unfold passPair
  split
  · apply (Big.smash_eq_base_iff Big _ _).mpr
    rcases h with ⟨i,hi⟩|h
    · fin_cases i
      · exact Or.inl (paint_zero f _ _ _ _ _ (hi.imp_right Or.inl))
      · exact Or.inl (paint_zero f _ _ _ _ _ (.inr (.inr (hi.imp_right Or.inl))))
      · exact Or.inr (paint_zero f _ _ _ _ _ (.inr (.inr (hi.imp_right Or.inl))))
      · exact Or.inr (paint_zero f _ _ _ _ _ (hi.imp_right Or.inl))
    · exact Or.inl (paint_zero f _ _ _ _ _ (.inr (.inr (.inr (.inr h)))))
  · rfl

def sweep (s : I) : Window Ix P Double where
  eval := ⟨fun z => passPair f s z.1 z.2,
    (passPair_cont f).comp (continuous_const.prodMk continuous_id)⟩
  side := fun t h p => passPair_dead f s t p (.inl h)
  point := fun t => passPair_dead f s t _ (.inr rfl)

theorem sweep_read {T : Based} [CompactSpace T.carrier] {R : Type} [Ring R]
    (b : Frame Ix P T) {n : ℕ} (u : Red Double R n) :
    b.read u (sweep f 0) = b.read u (sweep f 1) := by
  exact b.read_hom u ⟨_,passPair_cont f⟩ (fun _ _ => rfl) (fun _ _ => rfl)
    (fun s => (sweep f s).side) (fun s => (sweep f s).point)

end Barratt.Pairing

end

/-! The two-pair chamber is the complementary cut of the ordinary
ordered chamber. The sum is null by the independent Moore coordinate. -/
noncomputable section
namespace Barratt.Pairing
open AS Based Bands Hit
open scoped unitInterval
attribute [local instance] Y_compact Y_t2 X_compact X_t2 q_compact q_t2 top_compact top_t2
  Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2


open Equiv

def colors : Perm Ix := swap 0 2 * swap 1 2
theorem colors_ok : colors 0 = 2 ∧ colors 1 = 0 ∧ colors 2 = 1 ∧ colors 3 = 3 := by decide

def links : Edges := (2,3)::triple
theorem valid_links : Valid links := by simp [links,Valid,triple]

variable {P T : Based} (f : P.Map (loops X)) {R : Type} [Ring R]
  (b : Frame Ix P T) [CompactSpace T.carrier] {n : ℕ} (u : Red Wide R n)

def linked := chamber (.initial colors) (fixed f) links (fixed_tied f valid_links)

theorem linked_read :
    b.read u (linked f) = b.read u (sectionAt f links valid_links) := by
  have h : VaryInputs (fun _ => fixed f) := fun _ => f.f.continuous.comp continuous_snd
  have go (e : Perm Ix) :
      b.read u (chamber (.initial e) (fixed f) links (fixed_tied f valid_links)) =
      b.read u (chamber .outer (fixed f) links (fixed_tied f valid_links)) := by
    have A := vary_read b u _ (Strips.first_vary e) _ h links (fun _ => fixed_tied f valid_links)
    have B := vary_read b u _ (Strips.second_vary e) _ h links (fun _ => fixed_tied f valid_links)
    rw [Strips.first_zero,Strips.middle] at A
    rw [Strips.second_zero] at B
    exact A.trans B.symm
  exact (go colors).trans (go 1).symm

theorem complementary {k : ℕ} (g : (Moore k).Map (loops X))
    (a : Frame Ix (Moore k) T) :
    a.read u (linked g) = -a.read u (sorted normal g) := by
  have e := section_cut g a u triple 2 3 good_triple valid_links (by simp [Valid,triple])
  have he : sectionAt g ((3,2)::triple) (by simp [Valid,triple]) = sorted normal g := by
    apply cut_eq (meets_raw normal _ (fixed_tied g (l := (3,2)::triple) (by simp [Valid,triple])))
      (meets_raw normal _ (fixed_tied g line_valid))
    intro t; simp only [triple,line,pass_cons,pass_empty]; tauto
  rw [primitive,he] at e
  rw [linked_read,eq_neg_iff_add_eq_zero]
  exact e.symm

end Barratt.Pairing

end

/-! Redistribute the four suspensions of the chronological test to
the four letters of the two-pair test. -/
noncomputable section
namespace Barratt.Pairing
open AS Based Bands Hit
open scoped unitInterval
attribute [local instance] Y_compact Y_t2 X_compact X_t2 q_compact q_t2 top_compact top_t2
  Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2


abbrev Core := Y.smash TopA

def pairDown : Root.Map (Core.smash Core) :=
  thenMap (groupPairs TopA Y Y Y) (tensorMap (copy Core) (tensorMap (copy Y) q))

def splitRight : (Core.smash Core).sus.sus.Map (Core.smash Big) :=
  thenMap (toRight Core Core) (tensorMap (copy Core) (splitTwo Y TopA))

def splitLeft : (Core.smash Big).sus.sus.Map Double :=
  thenMap (toLeft Core Big) (tensorMap (splitFlipped Y TopA) (copy Big))

def spread : (Root.susp 4).Map Double :=
  thenMap (suspMap pairDown 4) (thenMap (susMap (susMap splitRight)) splitLeft)

def across : Wide.Map Double := thenMap (suspMap suppress 4) spread

theorem pairDown_apply (y : Slots) :
    pairDown.f (suppress.f (packet y)) =
    Core.pair Core (Y.pair TopA (y 1,q.f (y 0)),Y.pair TopA (y 2,q.f (y 3))) := by
  change pairDown.f ((TopA.smash Y).pair (Y.smash Y)
    (TopA.pair Y (q.f (y 0),y 2),Y.pair Y (y 1,y 3))) = _
  rw [pairDown,then_f,groupPairs_apply,tensor_apply,tensor_apply,copy_f,copy_f]

theorem across_display (x : Tuple) :
    across.f (display x) =
    Big.pair Big (X.pair Q (x 1,pinch.f (x 0)),X.pair Q (x 2,pinch.f (x 3))) := by
  obtain ⟨⟨t,y⟩,rfl⟩ := scatter_onto x
  rw [display_apply]
  change across.f (Slot.suspended Full 4 (t,packet y)) = _
  rw [across,then_f,Slot.suspended_natural,spread,then_f,Slot.suspended_natural,
    pairDown_apply,then_f]
  change splitLeft.f ((susMap (susMap splitRight)).f
    ((Core.smash Core).sus.sus.sus.meridian (t 0,(Core.smash Core).sus.sus.meridian
    (t 1,(Core.smash Core).sus.meridian (t 2,(Core.smash Core).meridian (t 3,
      Core.pair Core (Y.pair TopA (y 1,q.f (y 0)),Y.pair TopA (y 2,q.f (y 3))))))))) = _
  rw [sus_f,sus_f,splitRight,then_f,toRight_apply,tensor_apply,copy_f]
  erw [splitTwo_apply]
  change splitLeft.f ((Core.smash Big).sus.meridian (t 0,(Core.smash Big).meridian
    (t 1,Core.pair Big (Y.pair TopA (y 1,q.f (y 0)),X.pair Q (scatter (t,y) 2,
      pinch.f (scatter (t,y) 3)))))) = _
  rw [splitLeft,then_f,toLeft_apply,tensor_apply,copy_f]
  erw [splitFlipped_apply]
  rfl

variable {i j k l : ℕ} (a : Red Y F₂ i) (b : Red TopA F₂ j)
  (c : Red Y F₂ k) (d : Red TopA F₂ l)

theorem spread_carries :
    Carries spread (((b.smash c).smash (a.smash (Red.pre q d))).susp 4)
      ((a.sus.smash b.sus).smash (c.sus.smash d.sus)) := by
  have g : Carries pairDown ((b.smash c).smash (a.smash (Red.pre q d)))
      ((a.smash b).smash (c.smash d)) :=
    (carries_groupPairs _ _ _ _).trans ((Carries.self (a.smash b)).smash
      ((Carries.self c).smash (Carries.pre q d)))
  have e : Carries splitRight ((a.smash b).smash (c.smash d)).sus.sus
      ((a.smash b).smash (c.sus.smash d.sus)) :=
    (carries_toRight _ _).trans ((Carries.self _).smash (carries_splitTwo c d))
  have h : Carries splitLeft ((a.smash b).smash (c.sus.smash d.sus)).sus.sus
      ((a.sus.smash b.sus).smash (c.sus.smash d.sus)) :=
    (carries_toLeft _ _).trans ((carries_splitFlipped a b).smash (Carries.self _))
  exact (g.susp 4).trans ((e.susp 2).trans h)

end Barratt.Pairing

end

/-! Interpretation of the odd ordered coefficient as the ordered
pairing of two reduced cohomology classes. -/
noncomputable section
namespace Barratt.Pairing
open AS Based Bands Hit
open scoped unitInterval
attribute [local instance] Y_compact Y_t2 X_compact X_t2 q_compact q_t2 top_compact top_t2
  Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2


open Classical
attribute [local instance] over_compact

theorem finish {P : Based} (f : P.Map (loops X)) :
    sweep f 1 = (linked f).post across := by
  apply window_ext
  intro t p
  change passPair f 1 t p = across.f ((linked f).eval (t,p))
  rw [passPair,paint_end,paint_end,linked,chamber_eval,apply_ite across.f,
    across.base,across_display]
  simp only [links,triple,pass_cons,pass_empty]
  by_cases h : t 2 ≤ t 1
  · rw [if_pos h]
    by_cases g : t 1 ≤ t 0
    · rw [if_pos g]
      by_cases e : t 2 ≤ t 3
      · rw [if_pos e,if_pos ⟨e,g,h,trivial⟩]
        rfl
      · rw [if_neg e,if_neg (fun r => e r.1)]
        exact (Big.smash_eq_base_iff Big _ _).mpr (.inr rfl)
    · rw [if_neg g,if_neg (show ¬(t 2 ≤ t 3 ∧ t 1 ≤ t 0 ∧ t 2 ≤ t 1 ∧ True) from fun r => g r.2.1)]
      exact (Big.smash_eq_base_iff Big _ _).mpr (.inl rfl)
  · rw [if_neg h,if_neg (fun r => h r.2.2.1)]

variable {k n : ℕ} (f : Extension k) (v : Red Double F₂ n)

theorem read_across :
    (arena k).read v (sweep f.map 0) = - (arena k).read (Red.pre across v) f.order := by
  rw [sweep_read,finish]
  have e : (arena k).read v ((linked f.map).post across) =
      (arena k).read (Red.pre across v) (linked f.map) := by
    rw [Frame.read_post]; rfl
  rw [e]
  exact complementary _ _ _

theorem read_order {m : ℕ} (w : Red Root F₂ m) (h : Carries spread (w.susp 4) v) :
    (arena k).read v (sweep f.map 0) = value (f.measure w) := by
  rw [read_across,f.measure_order,Frame.read_post]
  have e : value (Red.pre across v).co = AS.back (suspMap suppress 4).f (value (w.susp 4).co) := by
    rw [← h.back_eq,AS.back_comp]; rfl
  rw [Frame.read,e]

variable (l : Letters (ZMod 4))
def first : Red V F₂ 48 := (Red.change modTwo l.a).smash (Red.change modTwo l.b).sus
def last : Red V F₂ 56 := (Red.change modTwo l.c).smash (Red.change modTwo l.d).sus

def wideFirst : Red Big F₂ 49 := (Red.change modTwo l.a).sus.smash (Red.change modTwo l.b).sus
def wideLast : Red Big F₂ 57 := (Red.change modTwo l.c).sus.smash (Red.change modTwo l.d).sus

theorem read_pair :
    (arena k).read ((wideFirst l).smash (wideLast l)) (sweep f.map 0) =
      value (coeff modTwo (f.measure l.dcab)) := by
  refine (read_order f _ _ (spread_carries (Red.change modTwo l.a) (Red.change modTwo l.b)
    (Red.change modTwo l.c) (Red.change modTwo l.d))).trans ?_
  symm
  apply Null.eq_value
  have g : Matches l.dY (Red.pre q (Red.change modTwo l.d)) := Null.myself _
  have h := ((((Matches.self l.b).smash (Matches.self l.c)).smash
    ((Matches.self l.a).smash g)).susp 4)
  have he := Null.pull h f.window.run.f.continuous
  rw [pull_sub,← coeff_pull] at he
  exact he

theorem odd_pair (g : Extension 3) (z : Oriented (ZMod 4)) :
    (arena 3).read ((wideFirst z.geometric.toLetters).smash (wideLast z.geometric.toLetters))
      (sweep g.map 0) ≠ 0 := by
  rw [read_pair]
  exact mt zero_value.mp (g.odd z)

end Barratt.Pairing

end

/-! The first end of the rotation is a double suspension of the
two-letter Hopf test. The changes of orientation are built into the
parametrization. -/
noncomputable section
namespace Barratt.Pairing
open AS Based Bands Hit
open scoped unitInterval
attribute [local instance] Y_compact Y_t2 X_compact X_t2 q_compact q_t2 top_compact top_t2
  Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2


variable {P : Based} (f : P.Map (loops X))

def probes : Hopf.Data P V V :=
  ⟨thenMap (alpha f) (tint true),thenMap (alpha f) (tint false),
    fun x => tint_clash ((alpha f).f x)⟩

def axes (P : Based) : Window Ix P (P.susp 4) where
  eval := ⟨fun z => Slot.suspended P 4
    (vec (unitInterval.symm (z.1 0)) (unitInterval.symm (z.1 3)) (z.1 2) (z.1 1),z.2),by
      apply (Slot.suspended P 4).continuous.comp
      apply Continuous.prodMk _ continuous_snd
      apply continuous_pi
      intro i; fin_cases i <;> simp only [vec] <;> fun_prop⟩
  side := by
    rintro t ⟨i,hi⟩ p
    refine Slot.suspended_boundary P 4 (vec (unitInterval.symm (t 0))
      (unitInterval.symm (t 3)) (t 2) (t 1)) ?_ p
    fin_cases i
    · refine ⟨0,?_⟩
      change unitInterval.symm (t 0) = 0 ∨ unitInterval.symm (t 0) = 1
      change t 0 = 0 ∨ t 0 = 1 at hi
      rcases hi with h|h <;> simp [h]
    · exact ⟨3,hi⟩
    · exact ⟨2,hi⟩
    · refine ⟨1,?_⟩
      change unitInterval.symm (t 3) = 0 ∨ unitInterval.symm (t 3) = 1
      change t 3 = 0 ∨ t 3 = 1 at hi
      rcases hi with h|h <;> simp [h]
  point := fun t => Slot.suspended_base P 4 (vec (unitInterval.symm (t 0))
    (unitInterval.symm (t 3)) (t 2) (t 1))

def widen : (V.smash V).sus.sus.Map Double :=
  thenMap (splitTwo V V) (tensorMap (Arrange.outer Y Q).map (Arrange.outer Y Q).map)

variable [CompactSpace P.carrier] [T2Space P.carrier]

def outerTest : (P.susp 4).Map Double :=
  thenMap (susMap (susMap (Hopf.test (probes f) 1))) widen

theorem start :
    sweep f 0 = (axes P).post (outerTest f) := by
  apply window_ext
  intro t p
  change passPair f 0 t p = (outerTest f).f (P.sus.sus.sus.meridian
    (unitInterval.symm (t 0),P.sus.sus.meridian
    (unitInterval.symm (t 3),P.sus.meridian (t 2,P.meridian (t 1,p)))))
  change passPair f 0 t p = widen.f ((V.smash V).sus.meridian
    (unitInterval.symm (t 0),(V.smash V).meridian (unitInterval.symm (t 3),
      (Hopf.test (probes f) 1).f (P.sus.meridian (t 2,P.meridian (t 1,p))))))
  rw [Hopf.test_end,passPair,paint_start,paint_start]
  by_cases e : t 2 ≤ t 1
  · rw [if_pos e,if_pos e,widen,then_f,splitTwo_apply,tensor_apply]
    rfl
  · rw [if_neg e,if_neg e,(V.smash V).meridian_base _ _ (.inr (.inr rfl)),
      (V.smash V).sus.meridian_base _ _ (.inr (.inr rfl)),widen.base]

variable (l : Letters (ZMod 4))
theorem widen_carries :
    Carries widen (((first l).smash (last l)).sus.sus)
      ((wideFirst l).smash (wideLast l)) :=
  (carries_splitTwo _ _).trans ((carries_outer _ _).smash (carries_outer _ _))

theorem sweep_exact {T : Based} (b : Frame Ix P T)
    (h : Exact (pull (Hopf.test (probes f) 1).f ((first l).smash (last l)).co)) :
    b.read ((wideFirst l).smash (wideLast l)) (sweep f 0) = 0 := by
  rw [start,Frame.read_post]
  let g := Hopf.test (probes f) 1
  let z := (first l).smash (last l)
  have he : Carries (outerTest f) ((Red.pre g z).susp 2)
      ((wideFirst l).smash (wideLast l)) :=
    ((Carries.pre g z).susp 2).trans (widen_carries l)
  rw [he.back_eq]
  exact (congrArg (AS.back (b.act (axes P)).f) ((Red.pre g z).susp_zero_value (zero_value.mpr h) 2)).trans (map_zero _)

attribute [local instance] Cone.moore_compact Cone.moore_t2

theorem hopf_nonzero (g : Extension 3) (z : Oriented (ZMod 4)) :
    ¬ Exact (pull (Hopf.test (probes g.map) 1).f
      ((first z.geometric.toLetters).smash (last z.geometric.toLetters)).co) :=
  fun h => odd_pair g z (sweep_exact g.map _ _ h)

end Barratt.Pairing

end
