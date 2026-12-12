import Barratt.AS.Upper
import Barratt.Comparison.Fundamental
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The class dual to the distinguished cell. Its pullback along the
characteristic map is a nonzero product of four sphere classes. -/
noncomputable section
namespace Barratt.AS
open UpperSlot

attribute [local instance] based_nonempty four_compact four_t2 seven_compact seven_t2
  circle_compact circle_t2 HP2_compact HP2_t2 upper_compact upper_t2
  Based.sus_compact Based.sus_t2 Based.susp_compact Based.susp_t2
  Based.smash_compact Based.smash_t2

theorem top_compact : CompactSpace TopA.carrier := (S1.sus.smash HP2).susp_compact 18
theorem top_t2 : T2Space TopA.carrier := (S1.sus.smash HP2).susp_t2 18
theorem V_compact : CompactSpace V.carrier := (S1.smash U).susp_compact 18
theorem V_t2 : T2Space V.carrier := (S1.smash U).susp_t2 18

attribute [local instance] top_compact top_t2 V_compact V_t2 Samelson.A_compact Samelson.A_t2

variable {R : Type} [Ring R]

def copy (D : Based) : D.Map D := ⟨ContinuousMap.id _,rfl⟩

theorem smash_left_detect {D E F : Based}
    [CompactSpace D.carrier] [T2Space D.carrier] [CompactSpace E.carrier]
    [T2Space E.carrier] [CompactSpace F.carrier] {n m : ℕ}
    (u : Red D R n) (v : Red E R m) (g : F.Map E)
    (hu : Strong u.co) (hv : Strong (pull g.f v.co)) :
    Strong (pull (Based.smashLeft D g).f (u.smash v).co) := by
  have he : Strong (pull (copy D).f u.co) := by
    change Strong (pull id u.co)
    rwa [pull_id]
  exact Red.smash_detect (copy D) g _ (fun _ _ => rfl) u v he hv

theorem product_detect {D E F G : Based}
    [CompactSpace E.carrier] [T2Space E.carrier] [CompactSpace F.carrier]
    [T2Space G.carrier] [CompactSpace G.carrier] {n m : ℕ}
    (u : Red E R n) (v : Red G R m) (f : D.Map E) (g : F.Map G)
    (hu : Strong (pull f.f u.co)) (hv : Strong (pull g.f v.co)) :
    Strong (pull (CellMap.product f g).f (u.smash v).co) :=
  Red.smash_detect f g _ (CellMap.product_pair _ _) u v hu hv

variable (i : Red S1 R 1) (h : Red HP2 R 4) (p : Red U R 8)

def lowerA : Red Slot.A R 23 := (i.smash h).susp 18
def upperB : Red TopA R 24 := (i.sus.smash h).susp 18
def upperC : Red V R 27 := (i.smash p).susp 18

theorem detect_A (hi : Strong i.co) (hh : Strong (pull CellMap.low.f h.co)) :
    Strong (pull CellMap.a.f (lowerA i h).co) :=
  Red.susp_detect (Based.smashLeft S1 CellMap.low) (i.smash h)
    (smash_left_detect i h _ hi hh) 18

theorem detect_B (hi : Strong i.co) (hh : Strong (pull CellMap.low.f h.co)) :
    Strong (pull CellMap.b.f (upperB i h).co) :=
  Red.susp_detect (Based.smashLeft S1.sus CellMap.low) (i.sus.smash h)
    (smash_left_detect i.sus h _ (i.sus_strong hi) hh) 18

theorem detect_C (hi : Strong i.co) (hp : Strong (pull CellMap.high.f p.co)) :
    Strong (pull CellMap.c.f (upperC i p).co) :=
  Red.susp_detect (Based.smashLeft S1 CellMap.high) (i.smash p)
    (smash_left_detect i p _ hi hp) 18

def distinguished : Red ReadCell.Target R 101 :=
  ((upperB i h).smash (upperC i p)).smash ((lowerA i h).smash (upperC i p))

theorem detect_characteristic (hi : Strong i.co) (hh : Strong (pull CellMap.low.f h.co))
    (hp : Strong (pull CellMap.high.f p.co)) :
    Strong (pull CellMap.characteristic.f (distinguished i h p).co) := by
  have ha := detect_A i h hi hh
  have hb := detect_B i h hi hh
  have hc := detect_C i p hi hp
  have e := product_detect (upperB i h) (upperC i p) CellMap.b CellMap.c hb hc
  have f := product_detect (lowerA i h) (upperC i p) CellMap.a CellMap.c ha hc
  exact product_detect _ _ _ _ e f

theorem cell_class (R : Type) [Ring R] [Nontrivial R] :
    ∃ v : Red ReadCell.Target R 101, Strong (pull CellMap.characteristic.f v.co) := by
  obtain ⟨i,hi⟩ := at_circle R
  obtain ⟨h,hh⟩ := projective_class R
  obtain ⟨p,hp⟩ := upper_class R
  exact ⟨distinguished i h p,detect_characteristic i h p hi hh hp⟩

end Barratt.AS

end

/-! Testing a cubical homotopy class by pullback of a cocycle to the
entire reduced cube. Only non-vanishing is tested here. -/
noncomputable section
namespace Barratt.AS
open CubeMap Sphere
open scoped unitInterval

variable {N : Type} [Nonempty N] {D E : Based} {n : ℕ}

theorem sphere_compact (N : Type) : CompactSpace (sphere N).carrier :=
  Quot.compactSpace (r := fun x y => x ∈ Cube.boundary N ∧ y ∈ Cube.boundary N)

attribute [local instance] sphere_compact

theorem descend_homotopic {g h : Rep N D} (he : GenLoop.Homotopic g h) :
    (descend g).f.Homotopic (descend h).f := by
  obtain ⟨H⟩ := he
  let L : C((N → I) × I,D.carrier) := ⟨fun p => H (p.2,p.1),by fun_prop⟩
  have hb (x : N → I) (hx : x ∈ Cube.boundary N) (t : I) : L.curry x t = D.pt :=
    (H.eq_fst t hx).trans (g.property x hx)
  let A : C((sphere N).carrier,C(I,D.carrier)) :=
    ⟨Quot.lift L.curry (fun x y h => ContinuousMap.ext fun t =>
      (hb x h.1 t).trans (hb y h.2 t).symm),continuous_quot_lift _ L.curry.continuous⟩
  refine ⟨{ toFun := fun p => A p.2 p.1,continuous_toFun := by fun_prop,
            map_zero_left := ?_,map_one_left := ?_ }⟩
  · intro x
    exact Quot.inductionOn x (fun y => H.apply_zero y)
  · intro x
    exact Quot.inductionOn x (fun y => H.apply_one y)

variable {R : Type} [Ring R]

def visible (v : Red D R n) : HomotopyGroup N D.carrier D.pt → Prop :=
  Quotient.lift (fun g : Rep N D => ¬Exact (pull (descend g).f v.co))
    (fun _ _ h => propext (not_congr (v.closed.homotopy_iff (descend_homotopic h))))

theorem visible_cl (v : Red D R n) (g : Rep N D) :
    visible v (cl g) ↔ ¬Exact (pull (descend g).f v.co) := Iff.rfl

theorem visible_post (v : Red E R n) (u : D.Map E) (g : Rep N D) :
    visible v (cl (post u g)) ↔ visible (Red.pre u v) (cl g) := by
  rw [visible_cl,visible_cl]
  change ¬Exact (pull _ _) ↔ ¬Exact (pull (descend g).f (pull u.f v.co))
  rw [pull_pull]
  have e : (descend (post u g)).f = u.f ∘ (descend g).f := by
    funext x
    exact Quot.inductionOn x fun _ => rfl
  rw [e]

theorem visible_good [T2Space D.carrier] (v : Red E R n) (f : D.Map E)
    (hf : Strong (pull f.f v.co)) {g : Rep N D} (hg : Chart.Good g) :
    visible v (cl (post f g)) := by
  rw [visible_post,visible_cl]
  exact (Red.by_homeo (D := sphere N) (Chart.homeo g hg) (Red.pre f v) hf).nonzero

variable [DecidableEq N]

theorem invisible_one (v : Red D R n) : ¬ visible (N := N) v 1 := by
  change ¬ visible v (cl (GenLoop.const : Rep N D))
  rw [visible_cl,not_not]
  have e : ⇑(descend (GenLoop.const : Rep N D)).f = (fun _ => D.pt) := by
    funext x
    exact Quot.inductionOn x fun _ => rfl
  rw [e]
  exact v.closed.constant D.pt

theorem visible_ne_one {v : Red D R n} {x : HomotopyGroup N D.carrier D.pt}
    (h : visible v x) : x ≠ 1 := fun e => invisible_one v (e ▸ h)

theorem visible_induced (v : Red E R n) (u : D.Map E)
    (x : HomotopyGroup N D.carrier D.pt) :
    visible v (induced N u x) ↔ visible (Red.pre u v) x :=
  Quotient.inductionOn x (visible_post v u)

end Barratt.AS

end

section

/-! A strong supported cocycle over R has the additive order of the
unit of R. Test the external product on a two-point space with values
zero and n. This avoids any appeal to a coefficient-change theorem. -/
namespace Barratt.AS
open Filter

variable {X Y R : Type} [Ring R]

theorem cup_right_nsmul (u v : Co X R) (n : ℕ) :
    cup u (n • v) = n • cup u v := by
  funext l
  induction l generalizing u with
  | nil => simp
  | cons x l ih =>
    rw [cup_cons,ih,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,cup_cons,
      smul_add,mul_smul_comm]

theorem cup_left_nsmul (u v : Co X R) (n : ℕ) :
    cup (n • u) v = n • cup u v := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,cup_add,ih,succ_nsmul]

theorem cross_slide (u : Co X R) (v : Co Y R) (n : ℕ) :
    cross u (n • v) = cross (n • u) v := by
  change cup (pull Prod.fst u) (n • pull Prod.snd v) =
    cup (n • pull Prod.fst u) (pull Prod.snd v)
  rw [cup_right_nsmul,cup_left_nsmul]

theorem vertex_nsmul (f : X → R) (n : ℕ) : n • vertex f = vertex (fun x => n • f x) := by
  funext l
  rcases l with _|⟨x,_|⟨y,l⟩⟩ <;> simp [vertex]

theorem probe {n : ℕ} (hn : (n : R) ≠ 0) : ¬ Exact (n • vertex (pick R)) := by
  rw [vertex_nsmul]
  rintro ⟨v,hv⟩
  have e (x : Fin 2) : n • pick R x = v [] := by
    obtain ⟨S,hS,hs⟩ := hv x
    have h := hs [x] (by simp [mem_of_mem_nhds hS])
    rw [Pi.sub_apply,d_cons,d_nil,sub_zero] at h
    exact sub_eq_zero.mp h
  have h := (e 1).trans (e 0).symm
  exact hn (by simpa [pick,nsmul_eq_mul] using h)

variable [TopologicalSpace X] {u : Co X R} {x : X}

theorem Germ.nsmul (h : Germ x u) (n : ℕ) : Germ x (n • u) := by
  obtain ⟨S,hS,hs⟩ := h
  exact ⟨S,hS,fun l hl => by simp [hs l hl]⟩

theorem Strong.order (h : Strong u) (hx : Germ x u) (n : ℕ) (he : Exact (n • u)) :
    (n : R) = 0 := by
  letI : Nonempty X := ⟨x⟩
  by_contra hn
  have hc : Closed (n • vertex (pick R)) := by rw [vertex_nsmul]; exact vertex_closed _
  apply h.product hc (probe hn)
  rw [cross_slide]
  exact exact_cup_left (he.pull continuous_fst)
    (Germ.pull (f := Prod.fst) (x := (x,(0:Fin 2))) (hx.nsmul _) continuous_fst.continuousAt)
    ((vertex_closed (pick R)).pull continuous_snd)

theorem Strong.divides {m : ℕ} {a : Co X (ZMod m)} (h : Strong a)
    (hx : Germ x a) (n : ℕ) (he : Exact (n • a)) : m ∣ n :=
  (ZMod.natCast_eq_zero_iff _ _).mp (h.order hx n he)

end Barratt.AS

end

/-! A Hurewicz pairing on the actual cube group. The two halves of
concatenation have disjoint support after the base point has been
removed. The cocycle is supported off that point. -/
noncomputable section
namespace Barratt.AS
open CubeMap
open scoped unitInterval
attribute [local instance] sphere_compact

variable {N : Type} [Nonempty N] {D : Based} {R : Type} [Ring R] {k : ℕ}

def onCube (v : Red D R k) (g : Rep N D) := pull (descend g).f v.co

theorem onCube_congr (v : Red D R k) {g h : Rep N D} (he : cl g = cl h) :
    Exact (onCube v g - onCube v h) :=
  v.closed.homotopic (descend_homotopic (Quotient.exact he.symm))

theorem onCube_one (v : Red D R k) : Exact (onCube v (GenLoop.const : Rep N D)) := by
  let g : Rep N D := GenLoop.const
  have e : ⇑(descend g).f = fun _ => D.pt := by
    funext x; exact Quot.inductionOn x fun _ => rfl
  change Exact (pull (descend g).f v.co)
  rw [e]
  exact v.closed.constant D.pt

variable [DecidableEq N] [T1Space D.carrier]

theorem onCube_add (v : Red D R k) (g h : Rep N D) (i : N) :
    Exact (onCube v (GenLoop.transAt i g h) - (onCube v g + onCube v h)) := by
  let a := GenLoop.transAt i g GenLoop.const
  let b := GenLoop.transAt i GenLoop.const h
  have ha : cl a = cl g :=
    (HomotopyGroup.mul_spec (i := i) (p := GenLoop.const) (q := g)).symm.trans (one_mul _)
  have hb : cl b = cl h :=
    (HomotopyGroup.mul_spec (i := i) (p := h) (q := GenLoop.const)).symm.trans (mul_one _)
  have he : Null (onCube v (GenLoop.transAt i g h) - (onCube v a + onCube v b)) := by
    apply paste (descend a).f.continuous (descend b).f.continuous
      (descend (GenLoop.transAt i g h)).f.continuous v.base
    intro x
    induction x using Quot.inductionOn with | _ t =>
    change (GenLoop.transAt i g h t = a t ∧ b t = D.pt) ∨
      (GenLoop.transAt i g h t = b t ∧ a t = D.pt)
    simp only [a,b,GenLoop.transAt,GenLoop.coe_copy]
    split
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩
  have hx := (onCube_congr v ha).add (onCube_congr v hb)
  rw [sub_add_sub_comm] at hx
  simpa only [sub_add_sub_cancel] using he.exact.add hx

def exactSub (X : Type) [TopologicalSpace X] (R : Type) [Ring R] : AddSubgroup (Co X R) where
  carrier := {u | Exact u}
  zero_mem' := Exact.zero
  add_mem' := fun a b => Exact.add a b
  neg_mem' := fun a => Exact.neg a

abbrev Readings (N R : Type) [Ring R] :=
  Co (sphere N).carrier R ⧸ exactSub (sphere N).carrier R

def reading (v : Red D R k) : HomotopyGroup N D.carrier D.pt → Readings N R :=
  Quotient.lift (fun g : Rep N D => QuotientAddGroup.mk' _ (onCube v g))
    (fun g h e => QuotientAddGroup.eq_iff_sub_mem.mpr (onCube_congr v
      (g := g) (h := h) (Quotient.sound e)))

omit [T1Space D.carrier] in
theorem reading_one (v : Red D R k) : reading (N := N) v 1 = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (onCube_one v)

theorem reading_mul (v : Red D R k) (x y : HomotopyGroup N D.carrier D.pt) :
    reading v (x*y) = reading v x + reading v y := by
  refine Quotient.inductionOn₂ x y ?_
  intro g h
  let i := Classical.arbitrary N
  refine (congrArg (reading v) (HomotopyGroup.mul_spec (i := i) (p := g) (q := h))).trans ?_
  change QuotientAddGroup.mk' _ (onCube v (GenLoop.transAt i h g)) =
    QuotientAddGroup.mk' _ (onCube v g) + QuotientAddGroup.mk' _ (onCube v h)
  rw [add_comm,← map_add]
  exact QuotientAddGroup.eq_iff_sub_mem.mpr (onCube_add v h g i)

theorem reading_pow (v : Red D R k) (x : HomotopyGroup N D.carrier D.pt) (n : ℕ) :
    reading v (x^n) = n • reading v x := by
  induction n with
  | zero => rw [pow_zero,reading_one]; exact (zero_nsmul _).symm
  | succ n ih => rw [pow_succ,reading_mul,ih,succ_nsmul]

theorem killed_cube (v : Red D R k) (g : Rep N D) (n : ℕ) (h : cl g ^ n = 1) :
    Exact (n • onCube v g) := by
  have e := (reading_pow v (cl g) n).symm.trans (by rw [h,reading_one])
  change n • (QuotientAddGroup.mk' _ (onCube v g)) = 0 at e
  rw [← map_nsmul] at e
  exact (QuotientAddGroup.eq_zero_iff _).mp e

theorem order_divisible {m : ℕ} (v : Red D (ZMod m) k) (g : Rep N D)
    (hs : Strong (onCube v g)) (n : ℕ) (h : cl g ^ n = 1) : m ∣ n :=
  hs.divides (Red.pre (descend g) v).base n (killed_cube v g n h)

end Barratt.AS

end
