import Barratt.Hit.Partition
import Barratt.Topology.MooreSeparate

/-! The three-time test smashed with an unrestricted fourth
evaluation is null on the Moore domain, by separating the input
of the fourth slot from the other three. -/
noncomputable section
namespace Barratt.Hit
open AS Sphere CubeMap Function
open scoped unitInterval

def free : I101 := ⟨2,by decide⟩
theorem independent : dir ≠ free := by decide
def singled (i : Ix) := decide (i = 3)

variable {k : ℕ} (f : (Moore k).Map (loops X))

def separate (s : I) : InputsAt (Moore k) :=
  fun i => Based.thenMap (Slide.press free (singled i) k independent s) f

theorem separate_cont : VaryInputs (separate f) := by
  intro i
  change Continuous (fun z : I × (Moore k).carrier =>
    f.f (Slide.move free (singled i) k independent z.2 z.1))
  fun_prop

theorem separate_start (i : Ix) (p : (Moore k).carrier) : (separate f 0 i).f p = f.f p :=
  congrArg f.f (Slide.press_start free (singled i) k independent p)

theorem separate_tied (s : I) : Tied triple (separate f s) := by
  intro i j h
  have he : singled i = singled j := by
    simp [triple] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  exact ⟨good_triple _ h,by unfold separate; rw [he]⟩

theorem separated (t : Times) (p : (Moore k).carrier) :
    display (look normal (separate f 1) t p) = Wide.pt := by
  have go (i : Ix) (h : (Slide.press free (singled i) k independent 1).f p = (Moore k).pt) :
      display (look normal (separate f 1) t p) = Wide.pt := by
    apply display_zero _ i
    have e : (separate f 1 i).f p = (loops X).pt := (congrArg f.f h).trans f.base
    unfold look
    rw [e]; exact (normal.atX i).base
  rcases Slide.press_end free k independent p with h|h
  · exact go 3 h
  · exact go 0 h

variable {T : Based} [CompactSpace T.carrier] {R : Type} [Ring R]
  (b : Frame Ix (Moore k) T) {n : ℕ} (u : Red Wide R n)

theorem primitive : b.read u (sectionAt f triple good_triple) = 0 := by
  have h := vary_read b u (fun _ => normal)
    (fun i => (normal.atX i).f.continuous.comp continuous_snd)
    _ (separate_cont f) _ (separate_tied f)
  have he : sectionAt f triple good_triple =
      chamber normal (separate f 0) triple (separate_tied f 0) := by
    apply window_ext
    intro t p
    rw [sectionAt,chamber_eval,chamber_eval]
    have e : look normal (separate f 0) t p = look normal (fixed f) t p := by
      funext i; unfold look; rw [separate_start]; rfl
    rw [e]
  rw [he,h]
  apply b.read_null
  intro t p
  rw [chamber_eval,separated,ite_self]

theorem shuffle :
    b.read u (sorted normal f) + (b.read u (switched f e1) +
      (b.read u (switched f e2) + b.read u (switched f e3))) = 0 := by
  rw [← partition,primitive]

end Barratt.Hit

end

/-! Interpretation of the shuffle on the very same cone used in
the Bockstein obstruction, including the reversal used by scan. -/
noncomputable section
namespace Barratt.Hit
open AS Sphere CubeMap Function Classical
open scoped unitInterval
attribute [local instance] Y_compact Y_t2 top_compact top_t2 Based.smash_compact Based.smash_t2
  Based.susp_compact Based.susp_t2 sphere_compact goal_t2

theorem over_compact (k : ℕ) : CompactSpace (Over k).carrier := Cone.compact _
attribute [local instance] over_compact

theorem over_vanish (k : ℕ) (R : Type) [Ring R] {n : ℕ} (h : n+2 ≤ 104) :
    Vanishes (Over k).carrier R (n+2) :=
  Cone.over_vanish _ _ R (s := 104) (by simp [Ix]) h

def arena (k : ℕ) : Frame Ix (Moore k) (Over k) := Frame.over Ix dir k

namespace Extension

variable {k m n : ℕ} (f : Extension k)

def order := sorted normal f.map

theorem window_as_order :
    f.window = (f.order.post (Based.suspMap suppress 4)).pre (GenLoop.symmAt 0 universal) := by
  apply window_ext
  intro t p
  let v : Loop := f.map.f p
  change shift.f (Hit.read v (undo t)) =
    (Based.suspMap suppress 4).f ((sorted normal f.map).eval (undo t,p))
  rw [sorted,chamber_eval,if_congr (pass_line (undo t)) rfl rfl,Hit.read]
  split
  · exact (display_pinch (seen v (undo t))).symm
  · rw [shift.base,(Based.suspMap suppress 4).base]

def topRead (u : Red Full (ZMod m) n) :=
  (arena k).read (u.susp 4) f.order

theorem measure_order (z : Red Root (ZMod m) n) :
    value (f.measure z) = - (arena k).read (z.susp 4)
      (f.order.post (Based.suspMap suppress 4)) := by
  change (arena k).read (z.susp 4) f.window = _
  rw [f.window_as_order]
  exact (arena k).read_inv _ _ (HomotopyGroup.inv_spec (i := (0 : Ix)) (p := universal)).symm

theorem measure_full (z : Red Root (ZMod m) n) (w : Red Full (ZMod m) n)
    (h : Null (pull suppress.f z.co - w.co)) :
    value (f.measure z) = - f.topRead w := by
  rw [f.measure_order,Frame.read_post]
  have e : AS.back (Based.suspMap suppress 4).f (value (z.susp 4).co) = value (w.susp 4).co :=
    (Red.susp_restrict suppress z w h 4).eq_value
  rw [e]; rfl

theorem all_orders (w : Red Full (ZMod m) n) :
    f.topRead w + ((arena k).read (w.susp 4) (switched f.map e1) +
      ((arena k).read (w.susp 4) (switched f.map e2) +
        (arena k).read (w.susp 4) (switched f.map e3))) = 0 :=
  shuffle f.map (arena k) (w.susp 4)

theorem low_reading (z : Red Root (ZMod m) 98) : Exact (f.measure z) :=
  over_vanish k (ZMod m) (n := 100) (by decide)
    _ ((z.susp 4).dim.pull _) ((z.susp 4).closed.pull f.window.run.f.continuous)

end Extension
end Barratt.Hit

end

/-! Reading any four chosen letters on the parameter product. The
first projection still factors through the Moore pinch. -/
noncomputable section
namespace Barratt.AS

variable {R : Type} [Ring R] {X : Type} [TopologicalSpace X]

theorem Null.cup_congr {u v a b : Co X R} (h : Null (u-v)) (k : Null (a-b)) :
    Null (cup u a - cup v b) := by
  have e := h.cup_left a
  have f := k.cup_right v
  rw [cup_sub] at e
  rw [cup_sub_right] at f
  exact e.chain f

theorem smash_at {D E : Based} [CompactSpace D.carrier] [T2Space D.carrier]
    [CompactSpace E.carrier] [T2Space E.carrier] {n m : ℕ}
    (u : Red D R n) (v : Red E R m) (f : C(X,D.carrier)) (g : C(X,E.carrier)) :
    Null (pull (fun x => D.pair E (f x,g x)) (u.smash v).co -
      cup (pull f u.co) (pull g v.co)) := by
  have e := (u.smash_pull v).pull (f.continuous.prodMk g.continuous)
  rw [pull_sub,cross,pull_cup,pull_pull,pull_pull,pull_pull] at e
  exact e

end Barratt.AS

namespace Barratt.Hit
open AS Function Equiv
attribute [local instance] Y_compact Y_t2 top_compact top_t2 Based.smash_compact Based.smash_t2
  Based.susp_compact Based.susp_t2 based_nonempty

variable {R : Type} [CommRing R] {n m k j : ℕ}

def factor (u : Red Y R n) (i : Ix) := pull (fun x : Slots => x i) u.co

theorem factor_closed (u : Red Y R n) (i : Ix) : Closed (factor u i) :=
  u.closed.pull (continuous_apply i)

theorem factor_base (u : Red Y R n) (i : Ix) (x : Slots) (h : x i = Y.pt) :
    Germ x (factor u i) :=
  Germ.pull (f := fun x : Slots => x i) (by rw [h]; exact u.base)
    (continuous_apply i).continuousAt

def fromRoot (u : Red Root R n) := Red.pre suppress u

theorem packet_four (b : Red TopA R n) (c : Red Y R m) (a : Red Y R k) (z : Red Y R j) :
    Null (pull packet (fromRoot ((b.smash c).smash (a.smash z))).co -
      prodFour (factor (Red.pre q b) 0) (factor c 2) (factor a 1) (factor z 3)) := by
  let f : C(Slots,TopA.carrier) := ⟨fun x => q.f (x 0),by fun_prop⟩
  let g (i : Ix) : C(Slots,Y.carrier) := ⟨fun x => x i,continuous_apply _⟩
  have h := smash_at (b.smash c) (a.smash z)
    ⟨fun x : Slots => TopA.pair Y (f x,g 2 x),by fun_prop⟩
    ⟨fun x : Slots => Y.pair Y (g 1 x,g 3 x),by fun_prop⟩
  have e := h.chain ((smash_at b c f (g 2)).cup_congr (smash_at a z (g 1) (g 3)))
  unfold fromRoot prodFour factor
  simp only [Red.pre,pull_pull]
  exact e

variable (l : Letters R)

theorem packet_dcab (e : Perm Ix) :
    Null (pull packet (pull (reorder e).f (fromRoot l.dcab).co) -
      prodFour (factor l.bY (e.symm 0)) (factor l.c (e.symm 2))
        (factor l.a (e.symm 1)) (factor l.dY (e.symm 3))) := by
  let g : Slots → Slots := fun x => x ∘ e.symm
  have hg : Continuous g := continuous_pi fun _ => continuous_apply _
  have h := (packet_four l.b l.c l.a l.dY).pull hg
  rw [pull_pull,show (reorder e).f ∘ packet = packet ∘ g from funext (reorder_packet e)]
  simp only [pull_sub,pull_pull,prodFour,pull_cup,factor] at h
  exact h

theorem row (e : Perm Ix) :
    AS.Row (factor l.bY (e.symm 0)) (factor l.c (e.symm 2))
      (factor l.a (e.symm 1)) (factor l.dY (e.symm 3)) :=
  ⟨l.bY.dim.pull _,l.c.dim.pull _,l.a.dim.pull _,l.dY.dim.pull _,
    factor_closed _ _,factor_closed _ _,factor_closed _ _,factor_closed _ _⟩

theorem row_faces (e : Perm Ix) (x : Slots) (h : packet x = Full.pt) :
    Row.faces (factor l.bY (e.symm 0)) (factor l.c (e.symm 2))
      (factor l.a (e.symm 1)) (factor l.dY (e.symm 3)) x := by
  obtain ⟨i,hi⟩ := (packet_base _).mp h
  have he : x (e.symm (e i)) = Y.pt := by rwa [e.symm_apply_apply]
  generalize e i = j at he
  fin_cases j
  · exact .inl (factor_base _ _ _ he)
  · exact .inr (.inr (.inl (factor_base _ _ _ he)))
  · exact .inr (.inl (factor_base _ _ _ he))
  · exact .inr (.inr (.inr (factor_base _ _ _ he)))

end Barratt.Hit

end

/-! The shuffle identity for the actual four readings with their
orientations. In balanced order, the last three middle factors
cross a pair of odd-degree generators. -/
noncomputable section
namespace Barratt.Hit
open AS Function Equiv
attribute [local instance] Y_compact Y_t2 top_compact top_t2 Based.smash_compact Based.smash_t2
  Based.susp_compact Based.susp_t2 based_nonempty

variable {R : Type} [CommRing R] (l : Letters R)

theorem exchange (e : Perm Ix) (z : Red Root R 102) (v : Co Slots R)
    (hv : Null (pull packet (fromRoot z).co - v))
    (h : Away (Row.faces (factor l.bY (e.symm 0)) (factor l.c (e.symm 2))
      (factor l.a (e.symm 1)) (factor l.dY (e.symm 3)))
      (prodFour (factor l.bY (e.symm 0)) (factor l.c (e.symm 2))
        (factor l.a (e.symm 1)) (factor l.dY (e.symm 3)) - -v)) :
    Exact (pull (reorder e).f (fromRoot l.dcab).co - -(fromRoot z).co) := by
  obtain ⟨w,hw,_,hg⟩ := h
  apply packet_collapse.exact_of_pull
    ((Red.pre (reorder e) (fromRoot l.dcab)).base.sub (fromRoot z).base.neg) (w := w)
  · rw [pull_sub,pull_neg]
    exact ((packet_dcab l e).minus hv.neg_both).chain hw
  · intro x hx; exact hg x (row_faces l e x hx)

theorem exchange1 :
    Exact (pull (reorder e1).f (fromRoot l.dcab).co - -(fromRoot l.cdab).co) :=
  exchange l e1 _ _ (packet_four l.b l.dY l.a l.c) (row l e1).first

theorem exchange2 :
    Exact (pull (reorder e2).f (fromRoot l.dcab).co - -(fromRoot l.cadb).co) :=
  exchange l e2 _ _ (packet_four l.b l.a l.dY l.c) (row l e2).second

theorem exchange3 :
    Exact (pull (reorder e3).f (fromRoot l.dcab).co - -(fromRoot l.cabd).co) :=
  exchange l e3 _ _ (packet_four l.d l.a l.bY l.c) (row l e3).third

namespace Extension

variable {m k : ℕ} (f : Extension k) (v : Letters (ZMod m))

theorem switched_read (e : Perm Ix) (z : Red Root (ZMod m) 102)
    (h : Exact (pull (reorder e).f (fromRoot v.dcab).co - -(fromRoot z).co)) :
    (arena k).read ((fromRoot v.dcab).susp 4) (switched f.map e) = value (f.measure z) := by
  rw [switched,Frame.read_post,back_minus _ _ _ h,map_neg]
  exact (f.measure_full z (fromRoot z) (Null.myself _)).symm

theorem signed_shuffle :
    value (f.measure v.dcab) =
      value (f.measure v.cdab) + (value (f.measure v.cadb) + value (f.measure v.cabd)) := by
  have h := f.all_orders (fromRoot v.dcab)
  rw [f.switched_read v _ _ (exchange1 v),f.switched_read v _ _ (exchange2 v),
    f.switched_read v _ _ (exchange3 v)] at h
  rw [f.measure_full v.dcab (fromRoot v.dcab) (Null.myself _)]
  exact (eq_neg_of_add_eq_zero_right h).symm

theorem shuffle_primitive : Exact (f.measure v.dcab -
    (f.measure v.cdab + (f.measure v.cadb + f.measure v.cabd))) := by
  apply eq_value.mp
  rw [map_add,map_add,f.signed_shuffle v]

end Extension
end Barratt.Hit

end

/-! The two precise consequences of an edge relation. These
statements concern the cochains constructed from an actual extension,
rather than formal word coefficients. -/
noncomputable section
namespace Barratt.AS

def modTwo : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) _

variable {X : Type} [TopologicalSpace X]

theorem reduce_exact (u : Co X (ZMod 4)) (h : Exact (coeff modTwo u)) :
    Exact ((2 : ℕ) • u) := by
  obtain ⟨w,hw⟩ := h
  let v := coeff (reduceZ 4) (liftZ w)
  have he : coeff modTwo v = w := by
    unfold v
    rw [coeff_comp,show modTwo.comp (reduceZ 4) = reduceZ 2 from Subsingleton.elim _ _,
      coeff_liftZ]
  have hc : Null (coeff modTwo (u-d v)) := by
    rw [coeff_sub,coeff_d,he]; exact hw
  refine ⟨(2 : ℕ) • v,?_⟩
  rw [d_nsmul,← smul_sub]
  have e : ∀ a : ZMod 4, modTwo a = 0 → 2 • a = 0 := by decide
  intro x
  obtain ⟨S,hS,hs⟩ := hc x
  exact ⟨S,hS,fun l hl => e _ (hs l hl)⟩

theorem two_zero (u : Co X (ZMod 2)) : (2 : ℕ) • value u = 0 := by
  have he : ∀ a : ZMod 2, 2 • a = 0 := by decide
  rw [← map_nsmul,show (2 : ℕ) • u = 0 from funext fun _ => he _,map_zero]

end Barratt.AS

namespace Barratt.Hit.Extension
open AS

variable {m k : ℕ} (f : Extension k) (v : Oriented (ZMod m))

def edge := f.measure v.ccbb + (f.measure v.cadb + f.measure v.cabd)

theorem defect_value :
    value (f.defect v) = value (f.edge v) - (2 : ℕ) • value (f.measure v.dcab) := by
  rw [edge,defect,map_add,map_add,map_sub,map_sub,two_smul,f.signed_shuffle v.toLetters]
  abel

theorem edge_nonzero (e : Extension 2) : ¬ Exact (e.edge Oriented.mod2) := by
  intro h
  apply e.four
  rw [← zero_value,e.defect_value,two_zero,sub_zero]
  exact zero_value.mpr h

theorem four_ne_of_edge (h : ∀ e : Extension 2, Exact (e.edge Oriented.mod2)) :
    Actual.x ^ 4 ≠ 1 := by
  intro hx
  obtain ⟨e⟩ := extend (k := 2) hx
  exact e.edge_nonzero (h e)

theorem pair_odd (e : Extension 3) (h : Exact (e.edge Oriented.mod4)) :
    ¬ Exact (coeff modTwo (e.measure Oriented.mod4.dcab)) := by
  intro hp
  have hg := zero_value.mpr (reduce_exact _ hp)
  rw [map_nsmul] at hg
  apply e.eight
  rw [← zero_value,e.defect_value,zero_value.mpr h,hg,sub_zero]

theorem eight_ne_of_edge_pair
    (h : ∀ e : Extension 3, Exact (e.edge Oriented.mod4))
    (p : ∀ e : Extension 3, Exact (coeff modTwo (e.measure Oriented.mod4.dcab))) :
    Actual.x ^ 8 ≠ 1 := by
  intro hx
  obtain ⟨e⟩ := extend (k := 3) hx
  exact e.pair_odd (h e) (p e)

end Barratt.Hit.Extension

end
