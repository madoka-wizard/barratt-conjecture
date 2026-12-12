import Barratt.AS.Cartan
import Barratt.AS.Arrange
import Barratt.Projective.Quotient

/-! Linearity of suspension modulo reduced coboundaries. The degrees
in a comparison need not be definitionally equal. -/
noncomputable section
namespace Barratt.AS.Red

attribute [local instance] Based.sus_compact Based.sus_t2 Based.susp_compact Based.susp_t2
variable {D : Based} [CompactSpace D.carrier] [T2Space D.carrier] {R : Type} [Ring R]
  {n m k : ℕ}

theorem sus_value (u : Red D R n) (v : Red D R m) (h : value u.co = value v.co) :
    value u.sus.co = value v.sus.co := by
  apply eq_value.mpr
  apply sus_exact_raw (u.base.sub v.base) (u.sus.base.sub v.sus.base) _ (eq_value.mp h)
  rw [pull_sub,raise_sub]
  exact u.raise_pull.minus v.raise_pull

theorem sus_sub_value (u : Red D R n) (v : Red D R m) (w : Red D R k)
    (h : value u.co = value v.co - value w.co) :
    value u.sus.co = value v.sus.co - value w.sus.co := by
  rw [← map_sub] at h ⊢
  apply eq_value.mpr
  apply sus_exact_raw (u.base.sub (v.base.sub w.base))
    (u.sus.base.sub (v.sus.base.sub w.sus.base)) _ (eq_value.mp h)
  rw [pull_sub,pull_sub,raise_sub,raise_sub]
  exact u.raise_pull.minus (v.raise_pull.minus w.raise_pull)

theorem sus_zero_value (u : Red D R n) (h : value u.co = 0) : value u.sus.co = 0 :=
  zero_value.mpr (sus_exact_raw u.base u.sus.base u.raise_pull (zero_value.mp h))

theorem susp_value (u : Red D R n) (v : Red D R m) (h : value u.co = value v.co) (p : ℕ) :
    value (u.susp p).co = value (v.susp p).co := by
  induction p with
  | zero => exact h
  | succ p ih => exact (u.susp p).sus_value (v.susp p) ih

theorem susp_sub_value (u : Red D R n) (v : Red D R m) (w : Red D R k)
    (h : value u.co = value v.co - value w.co) (p : ℕ) :
    value (u.susp p).co = value (v.susp p).co - value (w.susp p).co := by
  induction p with
  | zero => exact h
  | succ p ih => exact (u.susp p).sus_sub_value (v.susp p) (w.susp p) ih

theorem susp_zero_value (u : Red D R n) (h : value u.co = 0) (p : ℕ) :
    value (u.susp p).co = 0 := by
  induction p with
  | zero => exact h
  | succ p ih => exact (u.susp p).sus_zero_value ih

theorem sq_susp (u : Red D F₂ n) (i p : ℕ) :
    value ((u.susp p).square i).co = value ((u.square i).susp p).co := by
  induction p with
  | zero => rfl
  | succ p ih =>
    exact ((u.susp p).sq_sus i).trans (((u.susp p).square i).sus_value ((u.square i).susp p) ih)

end Barratt.AS.Red

end

/-! Exterior products on reduced cohomology. The primitive has to
vanish along the entire wedge in order to descend. -/
noncomputable section
namespace Barratt.AS

attribute [local instance] Based.smash_compact Based.smash_t2
variable {D E : Based} [CompactSpace D.carrier] [T2Space D.carrier]
  [CompactSpace E.carrier] [T2Space E.carrier] {R : Type} [Ring R]
  {n m k l : ℕ}

theorem smash_exact_l {u : Co D.carrier R} (v : Red E R m)
    {w : Co (D.smash E).carrier R} (hu : Germ D.pt u) (hw : Germ (D.smash E).pt w)
    (e : Null (pull (D.pair E) w - cross u v.co)) (h : Exact u) : Exact w := by
  obtain ⟨z,hz,hf⟩ := h.based_primitive hu
  apply (smash_collapse D E).exact_of_pull hw (w := cross z v.co) _ (cross_support hz v.base)
  rw [d_cross _ _ hz.nil v.base.nil,← sub_sub]
  have he := hf.cross_left v.co
  rw [sub_cross] at he
  exact (e.chain he).sub (Null.cross_right v.closed _)

theorem smash_exact_r (u : Red D R n) {v : Co E.carrier R}
    {w : Co (D.smash E).carrier R} (hv : Germ E.pt v) (hw : Germ (D.smash E).pt w)
    (e : Null (pull (D.pair E) w - cross u.co v)) (h : Exact v) : Exact w := by
  obtain ⟨z,hz,hf⟩ := h.based_primitive hv
  apply (smash_collapse D E).exact_of_pull hw (w := cross (twist u.co) z) _
    (cross_support u.base.twist hz)
  rw [d_cross _ _ u.base.twist.nil hz.nil,twist_twice,add_comm,← sub_sub,d_twist]
  have he := hf.cross_right u.co
  rw [cross_sub] at he
  exact (e.chain he).sub ((Null.twist u.closed).neg.cross_left _)

namespace Red

theorem smash_zero_l (u : Red D R n) (v : Red E R m) (h : value u.co = 0) :
    value (u.smash v).co = 0 :=
  zero_value.mpr (smash_exact_l v u.base (u.smash v).base (u.smash_pull v) (zero_value.mp h))

theorem smash_zero_r (u : Red D R n) (v : Red E R m) (h : value v.co = 0) :
    value (u.smash v).co = 0 :=
  zero_value.mpr (smash_exact_r u v.base (u.smash v).base (u.smash_pull v) (zero_value.mp h))

theorem smash_value_l (u : Red D R n) (v : Red E R m) (w : Red D R k)
    (h : value u.co = value w.co) : value (u.smash v).co = value (w.smash v).co := by
  apply eq_value.mpr
  apply smash_exact_l v (u.base.sub w.base) ((u.smash v).base.sub (w.smash v).base)
    _ (eq_value.mp h)
  rw [pull_sub,sub_cross]
  exact (u.smash_pull v).minus (w.smash_pull v)

theorem smash_value_r (u : Red D R n) (v : Red E R m) (w : Red E R k)
    (h : value v.co = value w.co) : value (u.smash v).co = value (u.smash w).co := by
  apply eq_value.mpr
  apply smash_exact_r u (v.base.sub w.base) ((u.smash v).base.sub (u.smash w).base)
    _ (eq_value.mp h)
  rw [pull_sub,cross_sub]
  exact (u.smash_pull v).minus (u.smash_pull w)

theorem smash_value (u : Red D R n) (v : Red E R m) (w : Red D R k) (t : Red E R l)
    (h : value u.co = value w.co) (e : value v.co = value t.co) :
    value (u.smash v).co = value (w.smash t).co :=
  (u.smash_value_l v w h).trans (w.smash_value_r v t e)

theorem smash_sub_l (u : Red D R n) (v : Red E R m) (w : Red D R k) (t : Red D R l)
    (h : value u.co = value w.co - value t.co) :
    value (u.smash v).co = value (w.smash v).co - value (t.smash v).co := by
  rw [← map_sub] at h ⊢
  apply eq_value.mpr
  apply smash_exact_l v (u.base.sub (w.base.sub t.base))
    ((u.smash v).base.sub ((w.smash v).base.sub (t.smash v).base)) _ (eq_value.mp h)
  rw [pull_sub,pull_sub,sub_cross,sub_cross]
  exact (u.smash_pull v).minus ((w.smash_pull v).minus (t.smash_pull v))

theorem smash_sub_r (u : Red D R n) (v : Red E R m) (w : Red E R k) (t : Red E R l)
    (h : value v.co = value w.co - value t.co) :
    value (u.smash v).co = value (u.smash w).co - value (u.smash t).co := by
  rw [← map_sub] at h ⊢
  apply eq_value.mpr
  apply smash_exact_r u (v.base.sub (w.base.sub t.base))
    ((u.smash v).base.sub ((u.smash w).base.sub (u.smash t).base)) _ (eq_value.mp h)
  rw [pull_sub,pull_sub,cross_sub,cross_sub]
  exact (u.smash_pull v).minus ((u.smash_pull w).minus (u.smash_pull t))

end Red
end Barratt.AS

end

/-! Functoriality of pointed coordinate changes. -/
noncomputable section
namespace Barratt.AS.Arrange
open Display
open scoped unitInterval
attribute [local instance] Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2 two_compact two_t2

variable {A B C D : Based} [CompactSpace A.carrier] [T2Space A.carrier]
  [CompactSpace B.carrier] [T2Space B.carrier] [CompactSpace C.carrier] [T2Space C.carrier]
  [CompactSpace D.carrier] [T2Space D.carrier]

def smash (f : Arrange A B) (g : Arrange C D) : Arrange (A.smash C) (B.smash D) :=
  same ((unit A).smash (unit C)) (((unit B).smash (unit D)).reindex
    (f.e.prodCongr g.e)) (by
      rintro ⟨x,y⟩
      exact (A.smash_eq_base_iff C x y).trans
        ((or_congr (f.reflects x).symm (g.reflects y).symm).trans
          (B.smash_eq_base_iff D _ _).symm))

theorem smash_apply (f : Arrange A B) (g : Arrange C D) (x : A.carrier) (y : C.carrier) :
    (f.smash g).e (A.pair C (x,y)) = B.pair D (f.e x,g.e y) := by
  unfold smash
  exact same_apply ((unit A).smash (unit C)) (((unit B).smash (unit D)).reindex
    (f.e.prodCongr g.e)) _ (x,y)

def sus (f : Arrange A B) : Arrange A.sus B.sus :=
  same (unit A).sus ((unit B).sus.reindex ((Homeomorph.refl I).prodCongr f.e)) (by
    rintro ⟨t,x⟩
    exact (A.meridian_eq_base_iff t x).trans
      ((or_congr_right (or_congr_right (f.reflects x).symm)).trans
        (B.meridian_eq_base_iff t _).symm))

theorem sus_apply (f : Arrange A B) (t : I) (x : A.carrier) :
    f.sus.e (A.meridian (t,x)) = B.meridian (t,f.e x) := by
  unfold sus
  exact same_apply (unit A).sus ((unit B).sus.reindex
    ((Homeomorph.refl I).prodCongr f.e)) _ (t,x)

def susp (f : Arrange A B) : (k : ℕ) → Arrange (A.susp k) (B.susp k)
  | 0 => f
  | k+1 => (susp f k).sus

def push (A B : Based) [CompactSpace A.carrier] [T2Space A.carrier]
    [CompactSpace B.carrier] [T2Space B.carrier] :
    (k : ℕ) → Arrange ((A.smash B).susp k) ((A.susp k).smash B)
  | 0 => refl _
  | k+1 => (push A B k).sus.trans (outer (A.susp k) B)

def addTwo (A : Based) [CompactSpace A.carrier] [T2Space A.carrier] :
    Arrange A (A.smash two) := by
  let f : C(A.carrier,(A.smash two).carrier) := ⟨fun x => A.pair two (x,(1:Fin 2)),
    (A.pair two).continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      have g (x : A.carrier) (e : f x = (A.smash two).pt) : x = A.pt :=
        ((A.smash_eq_base_iff two x (1:Fin 2)).mp e).resolve_right (by decide : (1:Fin 2) ≠ 0)
      rcases (smash_collapse A two).off (a,(1:Fin 2)) (b,(1:Fin 2)) h with e|e
      · exact (g _ e).trans (g _ (h.symm.trans e)).symm
      · exact (Prod.mk.inj e).1
    · intro x
      obtain ⟨⟨a,t⟩,rfl⟩ := (smash_collapse A two).onto x
      rcases show t = two.pt ∨ t = (1:Fin 2) from
        (by have he : ∀ i : Fin 2, i = 0 ∨ i = 1 := (by decide); exact he t) with rfl|rfl
      · exact ⟨A.pt,(A.pair_left _ _).trans (A.pair_right _ _).symm⟩
      · exact ⟨a,rfl⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf) f.continuous,
    A.pair_left _ _⟩

end Barratt.AS.Arrange

end

/-! Composition rules for comparisons of supported classes. Degrees
are separate indices to permit reassociation without transport. -/
noncomputable section
namespace Barratt.AS
open Based

variable {A B C D : Based} {n m k l : ℕ} {R : Type} [Ring R]

def Carries (f : A.Map B) (u : Red A R n) (v : Red B R m) :=
  value (pull f.f v.co) = value u.co

def tensorMap (f : A.Map B) (g : C.Map D) : (A.smash C).Map (B.smash D) :=
  thenMap (smashRight f C) (smashLeft B g)

theorem tensor_apply (f : A.Map B) (g : C.Map D) (x : A.carrier) (y : C.carrier) :
    (tensorMap f g).f (A.pair C (x,y)) = B.pair D (f.f x,g.f y) := rfl

namespace Carries

variable {f : A.Map B} {u : Red A R n} {v : Red B R m}

theorem back_eq (h : Carries f u v) : back f.f (value v.co) = value u.co := h
theorem self (u : Red A R n) : Carries (copy A) u u := by
  change value (pull id u.co) = _; rw [pull_id]

theorem pre (f : A.Map B) (v : Red B R m) : Carries f (Red.pre f v) v := rfl

theorem trans {g : B.Map C} {w : Red C R k} (h : Carries f u v) (e : Carries g v w) :
    Carries (thenMap f g) u w := by
  have t := (congrArg (back f.f) e.back_eq).trans h.back_eq
  rw [back_comp] at t
  exact t

theorem reverse {e : Arrange A B} (h : Carries e.map u v) : Carries e.symm.map v u := by
  have t := congrArg (back e.symm.map.f) h.back_eq
  rw [back_value,back_value,back_value,pull_pull,
    show (e.map.f ∘ e.symm.map.f) = id from funext e.e.apply_symm_apply,pull_id] at t
  exact t.symm

theorem modif {g : A.Map B} (h : Carries f u v) (e : ∀ x, f.f x = g.f x) :
    Carries g u v := by
  unfold Carries
  rw [← funext e]; exact h

variable [CompactSpace A.carrier] [T2Space A.carrier] [CompactSpace B.carrier]
  [T2Space B.carrier] [CompactSpace C.carrier] [T2Space C.carrier]
  [CompactSpace D.carrier] [T2Space D.carrier]

theorem susp (h : Carries f u v) (j : ℕ) :
    Carries (suspMap f j) (u.susp j) (v.susp j) :=
  (Red.susp_restrict f v (Red.pre f v) (Null.myself _) j).eq_value.trans
    ((Red.pre f v).susp_value u h j)

theorem smash {g : C.Map D} {w : Red C R k} {z : Red D R l}
    (h : Carries f u v) (e : Carries g w z) :
    Carries (tensorMap f g) (u.smash w) (v.smash z) :=
  (Red.smash_restrict f g _ (tensor_apply f g) v z).eq_value.trans
    (Red.smash_value _ _ _ _ h e)

end Carries
end Barratt.AS

end

/-! A cellular upper bound transported through products, quotients
and suspension. Only upper bounds are needed, so no freeness of a
cellular complex or Künneth isomorphism is assumed. -/
noncomputable section
namespace Barratt.AS
open Arrange
attribute [local instance] Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2 two_compact two_t2

abbrev Sizes := ℕ → ℕ
structure Cells (A : Based) (p : Sizes → Sizes) where
  collar : PointCollar A
  bound : ∀ {T : Based} [CompactSpace T.carrier] [T2Space T.carrier] {f : Sizes},
    PointCollar T → Budget T f → Budget (T.smash A) (p f)

variable {A B C : Based} {p q : Sizes → Sizes}

def Arrange.collar (e : Arrange A B) (c : PointCollar B) : PointCollar A where
  cut := c.cut.comp e.e
  move := ⟨fun x => e.e.symm (c.move (e.e x.1,x.2)),by fun_prop⟩
  start x := by change e.e.symm (c.move (e.e x,0)) = _; rw [c.start,e.e.symm_apply_apply]
  zero x hx := c.zero _ ((e.reflects x).mpr hx)
  fixed x hx t := by
    change e.e.symm (c.move (e.e x,t)) = _
    rw [c.fixed _ ((e.reflects x).mpr hx),e.e.symm_apply_apply]
  final x hx := by
    change e.e.symm (c.move (e.e x,1)) = _
    rw [c.final (e.e x) hx]; exact e.symm.base

theorem Budget.reindex {f : Sizes} (b : Budget B f) (e : Arrange A B) : Budget A f :=
  fun n => (b n).homeo e.e

def zero_cells : Cells two id where
  collar := two_collar
  bound {T} _ _ _ _ h := h.reindex (addTwo T).symm

variable [CompactSpace A.carrier] [T2Space A.carrier] [CompactSpace B.carrier]
  [T2Space B.carrier] [CompactSpace C.carrier] [T2Space C.carrier]

theorem Cells.sizes (a : Cells A p) : Budget A (p pointBits) :=
  (a.bound two_collar two_budget).reindex ((addTwo A).trans (swap A two))

def Cells.reindex (b : Cells B p) (e : Arrange A B) : Cells A p where
  collar := e.collar b.collar
  bound {T} _ _ _ c h := (b.bound c h).reindex ((refl T).smash e)

def Cells.smash (a : Cells A p) (b : Cells B q) : Cells (A.smash B) (q ∘ p) where
  collar := a.collar.smash b.collar
  bound {T} _ _ _ c h :=
    (b.bound (c.smash a.collar) (a.bound c h)).reindex (assoc T A B)

def Cells.susp (a : Cells A p) (k : ℕ) : Cells (A.susp k) (delay k ∘ p) where
  collar := a.collar.susp k
  bound {T} _ _ _ c h := by
    have e := (swap T (A.susp k)).trans ((push A T k).symm.trans ((swap A T).susp k))
    exact ((a.bound c h).susp (c.smash a.collar) k).reindex e

def Cells.pair {i : A.Map B} {r : B.Map C} (h : Pair i r) (c : PointCollar B)
    (a : Cells A p) (b : Cells C q) : Cells B (fun f n => p f n + q f n) where
  collar := c
  bound {T} _ _ _ v w n := (h.smash T).count (a.bound v w n) (b.bound v w n)

end Barratt.AS

end

/-! The cellular size functions for the circle, projective plane
and the Moore space used in the test. -/
noncomputable section
namespace Barratt.AS
open UpperSlot
attribute [local instance] Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2 two_compact two_t2 circle_compact circle_t2
  four_compact four_t2 HP2_compact HP2_t2 Moore2_compact Moore2_t2 upper_compact upper_t2

def circle_cells : Cells S1 (delay 1) := by
  let e := Equiv.refl Unit
  exact (zero_cells.susp 1).reindex
    ⟨charts e Chart.one_good loop2_good,charts_base e Chart.one_good loop2_good⟩

def line_cells : Cells CellMap.S4 (delay 4) := by
  let e : Fin 4 ≃ Fin 3 ⊕ Unit := Fintype.equivOfCardEq (by simp)
  have f : Chart.Good (D := CellMap.S4) Chart.four := Chart.four_good
  have g := Chart.susp_good 3 _ loop2_good
  exact (zero_cells.susp 4).reindex ⟨charts e f g,charts_base e f g⟩

def upper_cells : Cells U (delay 4 ∘ delay 4) :=
  (line_cells.smash line_cells).reindex ⟨Plane.identify,Plane.upper.base⟩

def planeSizes (p : Sizes) (n : ℕ) := delay 4 p n + delay 4 (delay 4 p) n

def plane_cells : Cells HP2 planeSizes :=
  Cells.pair plane_pair Collar.projective line_cells upper_cells

def mooreSizes (p : Sizes) (n : ℕ) := delay 1 p n + delay 1 (delay 1 p) n

def moore_cells : Cells Moore2 mooreSizes :=
  Cells.pair moore_pair Collar.moore circle_cells (circle_cells.susp 1)

end Barratt.AS

end
