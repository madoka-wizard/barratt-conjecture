import Barratt.AS.Bock.One
import Barratt.AS.Adem.Edge
import Barratt.AS.Sq.Row
import Barratt.AS.MooreVanish

/-! Lifts across the coefficient sequence and division of a class
which vanishes under reduction. -/
noncomputable section
namespace Barratt.AS

variable {X Y : Type} {n : ℕ}

theorem mod_bits (u : Co X F₂) : coeff modTwo (bits u) = u := by
  have he : ∀ a : F₂, modTwo (digit a) = a := by decide
  exact funext fun _ => he _

theorem mod_twice (u : Co X F₂) : coeff modTwo (twiceBits u) = 0 := by
  have he : ∀ a : F₂, modTwo (twiceDigit a) = 0 := by decide
  exact funext fun _ => he _

theorem bits_pull (f : X → Y) (u : Co Y F₂) : pull f (bits u) = bits (pull f u) := rfl
theorem twice_pull (f : X → Y) (u : Co Y F₂) :
    pull f (twiceBits u) = twiceBits (pull f u) := rfl

theorem twice_add (u v : Co X F₂) : twiceBits (u+v) = twiceBits u + twiceBits v :=
  funext fun _ => map_add twiceDigit _ _
theorem twice_sub (u v : Co X F₂) : twiceBits (u-v) = twiceBits u - twiceBits v :=
  funext fun _ => map_sub twiceDigit _ _

theorem d_twice (u : Co X F₂) : d (twiceBits u) = twiceBits (d u) := by
  funext l
  induction l generalizing u with
  | nil => exact (map_zero twiceDigit).symm
  | cons x l ih =>
    rw [d_cons,show front x (twiceBits u) = twiceBits (front x u) from rfl,ih]
    exact (map_sub twiceDigit (u l) (d (front x u) l)).symm

variable [TopologicalSpace X] {u v : Co X F₂} {x : X}

theorem Germ.twiceBits (h : Germ x u) : Germ x (AS.twiceBits u) := by
  obtain ⟨S,hS,hs⟩ := h
  exact ⟨S,hS,fun l hl => (congrArg twiceDigit (hs l hl)).trans (map_zero _)⟩

theorem Germ.bits (h : Germ x u) : Germ x (AS.bits u) := by
  obtain ⟨S,hS,hs⟩ := h
  exact ⟨S,hS,fun l hl => (congrArg digit (hs l hl)).trans (by decide : digit 0 = 0)⟩

theorem Null.twiceBits (h : Null u) : Null (AS.twiceBits u) := fun x => (h x).twiceBits

theorem null_double (u : Co X F₂) : Null (twiceBits u) ↔ Null u := by
  refine ⟨fun h x => ?_,Null.twiceBits⟩
  have he : ∀ a : F₂, twiceDigit a = 0 → a = 0 := by decide
  obtain ⟨S,hS,hs⟩ := h x
  exact ⟨S,hS,fun l hl => he _ (hs l hl)⟩

theorem Exact.twiceBits (h : Exact u) : Exact (AS.twiceBits u) := by
  obtain ⟨v,hv⟩ := h
  refine ⟨AS.twiceBits v,?_⟩
  rw [d_twice,← twice_sub]; exact hv.twiceBits

theorem Closed.twiceBits (h : Closed u) : Closed (AS.twiceBits u) := by
  unfold Closed; rw [d_twice]; exact Null.twiceBits h

omit [TopologicalSpace X] in
theorem Len.twiceBits (h : Len n u) : Len n (AS.twiceBits u) :=
  fun l hl => (congrArg twiceDigit (h l hl)).trans (map_zero _)

variable {D : Based}

theorem lift_sq_one (v : Red D F₂ (n+1)) (h : Exact (v.square 1).co) :
    ∃ a : Red D (ZMod 4) (n+1), coeff modTwo a.co = v.co := by
  obtain ⟨w,hw,hb,he⟩ := h.relative (v.square 1).dim (v.square 1).base
  let a := bits v.co - twiceBits w
  have ha : Len (n+2) a :=
    (show Len (n+2) (bits v.co) from fun l hl =>
      (congrArg digit (v.dim l hl)).trans (by decide : digit 0 = 0)).sub hw.twiceBits
  have hc : Closed a := by
    unfold Closed a
    rw [d_sub,d_twice]
    apply (sq_one_bock v.dim v.closed).chain
    rw [← twice_sub]; exact he.twiceBits
  refine ⟨⟨a,ha,hc,v.base.bits.sub hb.twiceBits⟩,?_⟩
  change coeff modTwo (bits v.co - twiceBits w) = _
  rw [coeff_sub,mod_bits,mod_twice,sub_zero]

theorem lift_sq_four (v : Red D F₂ 102) (h₁ : Exact (v.square 1).co)
    (h₂ : Exact (v.square 2).co) :
    ∃ a : Red D (ZMod 4) 106, coeff modTwo a.co = (v.square 4).co := by
  letI := based_nonempty D
  exact lift_sq_one (n := 105) (v.square 4) (sq_one_four_zero v.dim v.closed v.base h₁ h₂)

end Barratt.AS

end

/-! A simultaneous lift of the square on the target, vanishing on
a finite list of maps. Attach one mapping cone at a time. Only the
two groups in degrees 102 and 103 of the source need vanish. -/
noncomputable section
namespace Barratt.AS
open Based

variable {K L : Based} {n i : ℕ}

theorem Cone.extend_class (a : K.Map L) (u : Red L F₂ n)
    (e : Exact (pull a.f u.co)) :
    ∃ v : Red (model a) F₂ n, pull (base a).f v.co = u.co := by
  obtain ⟨w,hw,hb,he⟩ := e.relative (u.dim.pull a.f) (Red.pre a u).base
  exact ⟨⟨extend (data a) u w,extend_len _ _ _ hw,extend_closed _ _ _ he,
      extend_base _ _ _ hb.nil⟩, extend_lower _ _ _ hb.nil⟩

theorem square_on_base (a : K.Map L) {u : Red L F₂ n} {v : Red (Cone.model a) F₂ n}
    (h : pull (Cone.base a).f v.co = u.co) (i : ℕ) :
    pull (Cone.base a).f (v.square i).co = (u.square i).co := by
  rw [Red.square_pre]
  change sq n i (pull (Cone.base a).f v.co) = _
  rw [h]; rfl

variable [CompactSpace K.carrier] [CompactSpace L.carrier]

theorem joint_lift (k₁ : Vanishes K.carrier F₂ 102) (k₂ : Vanishes K.carrier F₂ 103)
    (u : Red L F₂ 102) (h₁ : Exact (u.square 1).co) (h₂ : Exact (u.square 2).co)
    (fs : List (K.Map L)) (m : ℕ := fs.length) (len : fs.length = m := by rfl) :
    ∃ v : Red L (ZMod 4) 106, coeff modTwo v.co = (u.square 4).co ∧
      ∀ a ∈ fs, Exact (pull a.f v.co) := by
  induction m generalizing L with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero len
    obtain ⟨v,hv⟩ := lift_sq_four u h₁ h₂
    exact ⟨v,hv,by simp⟩
  | succ m ih =>
    obtain ⟨a,fs,rfl⟩ : ∃ a t, fs = a::t := by
      cases fs with
      | nil => simp at len
      | cons a t => exact ⟨a,t,rfl⟩
    rw [List.length_cons,Nat.succ.injEq] at len
    letI := Cone.compact a
    obtain ⟨w,hw⟩ := Cone.extend_class a u (k₁ _ (u.dim.pull _) (u.closed.pull a.f.continuous))
    have ha : Exact (w.square 1).co :=
      Cone.exact_over (a := a) (n := 101) (w.square 1).closed (w.square 1).dim
        (by rwa [square_on_base a (u := u) (v := w) hw]) k₁
    have hb : Exact (w.square 2).co :=
      Cone.exact_over (a := a) (n := 102) (w.square 2).closed (w.square 2).dim
        (by rwa [square_on_base a (u := u) (v := w) hw]) k₂
    obtain ⟨v,hv,he⟩ := ih w ha hb (fs.map (fun b => thenMap b (Cone.base a))) (by rwa [List.length_map])
    refine ⟨Red.pre (Cone.base a) v,?_,?_⟩
    · change coeff modTwo (pull _ v.co) = _
      rw [coeff_pull,hv,square_on_base a (u := u) (v := w) hw]
    · intro b h
      rcases List.mem_cons.mp h with rfl|e
      · change Exact (pull b.f (pull (Cone.base b).f v.co))
        rw [pull_pull]
        exact (v.closed.homotopy_iff (Cone.contract b)).mpr (v.closed.constant _)
      · have d := he (thenMap b (Cone.base a)) (List.mem_map.mpr ⟨b,e,rfl⟩)
        change Exact (pull b.f (pull (Cone.base a).f v.co))
        rw [pull_pull]; exact d

end Barratt.AS

end

/-! Division of classes in the kernel of reduction modulo two. -/
noncomputable section
namespace Barratt.AS

variable {X : Type} [TopologicalSpace X] {D : Based} {n : ℕ}

theorem divide_two (w : Red D (ZMod 4) n) (h : Exact (coeff modTwo w.co)) :
    ∃ t : Red D F₂ n, value w.co = value (twiceBits t.co) := by
  obtain ⟨v,hv,hb,he⟩ := h.relative (w.dim.coeff _) (w.base.coeff _)
  let a := w.co - d (bits v)
  have hl : Len (n+1) a := w.dim.sub
    (show Len n (bits v) from fun l ll =>
      (congrArg digit (hv l ll)).trans (by decide : digit 0 = 0)).d
  have ha : Germ D.pt a := w.base.sub hb.bits.d
  have hc : Closed a := w.closed.sub (Exact.d _).closed
  have hm : Null (coeff modTwo a) := by
    unfold a; rw [coeff_sub,coeff_d,mod_bits]; exact he
  let t := carry ∘ a
  have ht : Null (a - twiceBits t) := by
    have e : ∀ x : ZMod 4, modTwo x = 0 → x - twiceDigit (carry x) = 0 := by decide
    intro x
    obtain ⟨S,hS,hs⟩ := hm x
    exact ⟨S,hS,fun l ll => e _ (hs l ll)⟩
  have tc : Closed t := by
    rw [Closed,← null_double,← d_twice]
    apply Null.finish _ hc
    rw [← d_sub]; exact ht.flip.d
  have tb : Germ D.pt t := by
    obtain ⟨S,hS,hs⟩ := ha
    exact ⟨S,hS,fun l ll => (congrArg carry (hs l ll)).trans (by decide : carry 0 = 0)⟩
  have tl : Len (n+1) t := fun l ll =>
    (congrArg carry (hl l ll)).trans (by decide : carry 0 = 0)
  refine ⟨⟨t,tl,tc,tb⟩,Eq.trans ?_ ht.eq_value⟩
  rw [show a = w.co - d (bits v) from rfl,map_sub,zero_value.mpr (Exact.d _),sub_zero]

theorem twice_value {u v : Co X F₂} (h : value u = value v) :
    value (twiceBits u) = value (twiceBits v) := by
  rw [eq_value,← twice_sub]; exact (eq_value.mp h).twiceBits

omit [TopologicalSpace X] in
theorem two_times (u : Co X (ZMod 4)) : twiceBits (coeff modTwo u) = 2 • u := by
  have e : ∀ x : ZMod 4, twiceDigit (modTwo x) = 2 • x := by decide
  exact funext fun _ => e _

end Barratt.AS

end

/-! The converse Bockstein implication and the bottom square
on the Moore space with attaching degree eight. -/
noncomputable section
namespace Barratt.AS
open Filter Set Topology
open scoped unitInterval

variable {X Y : Type} {D E : Based} {n m : ℕ}
attribute [local instance] based_nonempty

def SqOneZero (D : Based) (n : ℕ) := ∀ u : Red D F₂ n, Exact (u.square 1).co

theorem sq_one_of_lift (v : Red D (ZMod 4) (n+1)) :
    Exact ((Red.change modTwo v).square 1).co := by
  let u := Red.change modTwo v
  let w := carry ∘ v.co
  have E : bits u.co = v.co + twiceBits w := by
    have e : ∀ a : ZMod 4, digit (modTwo a) = a + twiceDigit (carry a) := by decide
    exact funext fun _ => e _
  refine ⟨w,?_⟩
  rw [← null_double,twice_sub,← d_twice]
  have h := sq_one_bock u.dim u.closed
  rw [E,d_add,add_sub_assoc] at h
  have g := h.sub v.closed
  rw [add_sub_cancel_left] at g
  exact g.flip

namespace Cone
open CubeMap
attribute [local instance] compact t2 sphere_compact cube_t2 moore_t2 moore_compact
variable {N : Type} [Nonempty N] [DecidableEq N] [Fintype N] (i : N)

theorem eight_exact (u : Red (sphere N) (ZMod 4) n) :
    Exact (pull (degreeMap i 3).f u.co) := by
  have hz : (2^3 : ℕ) • u.co = 0 := by
    have h : ∀ a : ZMod 4, (2^3 : ℕ) • a = 0 := by decide
    funext l; rw [Pi.smul_apply]; exact h _
  have E : reading u (cl (repeatDouble i 3 universal)) = 0 := by
    rw [cl_repeat,reading_pow]
    change (2^3 : ℕ) • (QuotientAddGroup.mk' _ (onCube u universal)) = 0
    rw [← map_nsmul,onCube,descend_id,pull_id,hz,map_zero]
  exact (QuotientAddGroup.eq_zero_iff _).mp E

theorem over_one (a : Fintype.card N = n+1) (p : 0 < n) :
    SqOneZero (Over i 3) (n+1) := by
  intro u
  let f := degreeMap i 3
  let x := Red.pre (base f) u
  have h : Exact (x.square 1).co :=
    cube_outside a (by omega) _ (x.square 1).dim (x.square 1).closed
  obtain ⟨v,hv⟩ := lift_sq_one x h
  obtain ⟨w,hw,hg,he⟩ := (eight_exact i v).relative (v.dim.pull _) (Red.pre f v).base
  let z : Red (Over i 3) (ZMod 4) (n+1) :=
    ⟨extend (data f) v w,extend_len _ _ _ hw,extend_closed _ _ _ he,extend_base _ _ _ hg.nil⟩
  have g : pull (base f).f z.co = v.co := extend_lower _ _ _ hg.nil
  let t := Red.change modTwo z
  have l : pull (base f).f t.co = x.co := by
    change pull (base f).f (coeff modTwo z.co) = _
    rw [← coeff_pull,g,hv]
  have b : Exact (pull (base f).f (u.co-t.co)) := by
    rw [pull_sub,l]; change Exact (x.co-x.co); rw [sub_self]; exact Exact.zero
  have e : value u.co = value t.co := by
    apply eq_value.mpr
    apply exact_over (n := n-1) (a := f) (u.closed.sub t.closed) _ b
    · rw [show n-1+1=n by omega]; exact cube_outside a (by omega)
    rw [show n-1+3=n+1+1 by omega]; exact u.dim.sub t.dim
  rw [← zero_value,u.square_congr t e,zero_value]
  exact sq_one_of_lift z

theorem moore_one (a : Fintype.card N = n+1) (p : 0 < n) :
    SqOneZero (moore i 3) (n+1) := by
  intro u
  apply (arc_pair i 3).inject _ arc_vanish
  rw [Red.square_pre]
  exact over_one i a p _

end Cone

end Barratt.AS

end

/-! Vanishing of the first square on suspensions, by a primitive
on the cylinder. The construction also works with two free ends. -/
noncomputable section
namespace Barratt.AS
open Filter Set Topology
open scoped unitInterval

variable {X Y : Type} {D E : Based} {n m : ℕ}
attribute [local instance] based_nonempty

namespace SqOneZero

theorem congr {u v : Co X F₂} [TopologicalSpace X] (p : 0 < n)
    (du : Len (n+1) u) (dv : Len (n+1) v) (cu : Closed u) (cv : Closed v)
    (e : Exact (u-v)) : value (sq n 1 u) = value (sq n 1 v) := by
  obtain ⟨w,hw,ew⟩ := e.primitive (du.sub dv)
  have ex := (ew.higher_congr ew (n-1)).exact.iff_of_sub.mpr
    (square_boundary (hw [] (by simp; omega)) _)
  have z := zero_value.mpr ex
  rw [sub_two,square_add cu cv] at z
  rw [sq,sq,if_pos (show 1 ≤ n from p),if_pos (show 1 ≤ n from p)]
  exact (eq_neg_of_add_eq_zero_left z).trans (by rw [← map_neg,neg_two])

theorem all (h : SqOneZero D n) (p : 0 < n)
    {u : Co D.carrier F₂} (d : Len (n+1) u) (c : Closed u) : Exact (sq n 1 u) := by
  obtain ⟨v,hv⟩ := point_class (A := D) d c
  rw [← zero_value,congr p d v.dim c v.closed (eq_value.mp hv),zero_value]
  exact h v

def corrected (n : ℕ) (u : Co X F₂) := higher n u (d u) + sq n 1 u

theorem natural (f : X → Y) (n : ℕ) (u : Co Y F₂) :
    pull f (corrected n u) = corrected n (pull f u) := by
  rw [corrected,pull_add,pull_higher,← d_pull,sq_pull]; rfl

theorem none (n : ℕ) : corrected n (0 : Co X F₂) = 0 := by
  rw [corrected,d_zero,higher_right_zero,zero_add,sq]; split
  · rw [higher_right_zero]
  · rfl

theorem size {w : Co X F₂} (h : Len (n+1) w) : Len (n+2) (corrected n w) := by
  refine Len.add ?_ (sq_len h 1)
  have e := higher_len h h.d n
  rwa [show n+(n+1)-n+1=n+2 by omega] at e

theorem boundary [TopologicalSpace X] {u w : Co X F₂}
    (h : Len (n+1) w) (g : Null (u - d w)) :
    Null (sq (n+1) 1 u - d (corrected n w)) := by
  have E := g.sq_congr (n+1) 1
  rwa [sq_primitive _ _ (by omega) (h [] (by simp)),Nat.add_sub_cancel] at E

theorem face (h : SqOneZero D n) (p : 0 < n) {w : Co X F₂} (hw : Len (n+1) w)
    (f : D.carrier → X) (c : Closed (pull f w)) : Exact (pull f (corrected n w)) := by
  rw [natural,corrected]
  exact (Null.higher_right c _ _).exact.add (h.all p (hw.pull _) c)

theorem sus [CompactSpace D.carrier] [T2Space D.carrier] (h : SqOneZero D n)
    (p : 0 < n) (c : PointCollar D) : SqOneZero D.sus (n+1) := by
  intro u
  obtain ⟨w,hw,he,hz,hs⟩ := cylinder_primitive u.closed u.base u.dim
  have ht := h.face p hw (endAt D 1)
    (face_closed u.base he (endAt D 1) (fun _ => D.meridian_base _ _ (.inr (.inl rfl))))
  obtain ⟨z,hz',h₁,h₂⟩ := top_correct (by rw [natural,hz,none]) (by rw [natural,hs,none]) ht
  apply sus_primitive c (u.square 1).closed (u.square 1).base (w := z) _ h₁ h₂
  change Null (pull D.meridian (sq (n+1) 1 u.co) - _)
  rw [hz',sq_pull]
  exact boundary hw he

end SqOneZero

end Barratt.AS

end

/-! A relative first square passes up the cone. The two boundary
primitives are corrected simultaneously before descending. -/
noncomputable section
namespace Barratt.AS
open Filter Set Topology
open scoped unitInterval

variable {X Y : Type} {D E : Based} {n m : ℕ}
attribute [local instance] based_nonempty

namespace SqOneZero

theorem ends {w : Co (I × D.carrier) F₂} (hw : Len (n+2) w)
    (h₀ : Exact (pull (endAt D 0) w)) (h₁ : Exact (pull (endAt D 1) w)) :
    ∃ z, d z = d w ∧ ∀ t : I, t = 0 ∨ t = 1 → Null (pull (Prod.mk t) z) := by
  obtain ⟨x,hx,ex⟩ := h₀.primitive (hw.pull _)
  obtain ⟨y,hy,ey⟩ := h₁.primitive (hw.pull _)
  have hn : (y-x) [] = 0 := (hy.sub hx) [] (by simp)
  let c := pull (Prod.snd : I × D.carrier → D.carrier) x + ramp (y-x)
  have e₀ : pull (Prod.mk (0:I)) c = x := by
    unfold c
    rw [pull_add,pull_pull,ramp_zero hn,add_zero]
    exact pull_id x
  have e₁ : pull (Prod.mk (1:I)) c = y := by
    unfold c
    rw [pull_add,pull_pull,ramp_one,show Prod.snd ∘ Prod.mk (1:I) =
      (id : D.carrier → D.carrier) from rfl,pull_id,add_sub_cancel]
  refine ⟨w - d c,by rw [d_sub,d_d,sub_zero],?_⟩
  rintro t (rfl|rfl)
  · rw [pull_sub,← d_pull,e₀]; exact ex
  · rw [pull_sub,← d_pull,e₁]; exact ey

open Cone

theorem cylinder_end {w v : Co (I × D.carrier) F₂} (e : Null (v - d w))
    (t : I) (h : Null (pull (endAt D t) v)) : Closed (pull (endAt D t) w) := by
  have g := e.pull (endAt D t).continuous
  rw [pull_sub,← d_pull] at g
  unfold Closed; simpa only [sub_sub_cancel] using h.sub g

variable [CompactSpace D.carrier] [CompactSpace E.carrier]
  {a : D.Map E}

theorem on_cone (h : SqOneZero D n) (p : 0 < n)
    {u : Co (model a).carrier F₂} (hu : Closed u) (hl : Len (n+2) u)
    (hg : Germ (tip a) u) (hb : Null (pull (base a).f u)) :
    Exact (sq (n+1) 1 u) := by
  have h₀ : Null (pull (endAt D 0) (pull (top (Rel a)) u)) := by
    rw [pull_pull,show top (Rel a) ∘ endAt D 0 = (base a).f ∘ a.f from funext (top_start a),
      ← pull_pull]; exact hb.pull a.f.continuous
  have h₁ : Null (pull (endAt D 1) (pull (top (Rel a)) u)) := by
    rw [pull_pull,show top (Rel a) ∘ endAt D 1 = fun _ => tip a from funext (top_end a)]
    exact Null.const hg
  obtain ⟨w,hw,ew⟩ := (cylinder hu).primitive (hl.pull _)
  obtain ⟨z,ez,hz⟩ := ends (size hw)
    (h.face p hw _ (cylinder_end ew _ h₀)) (h.face p hw _ (cylinder_end ew _ h₁))
  obtain ⟨y,ey,hy⟩ := straight hz
  have ed := ey.d
  rw [d_sub,ez] at ed
  have q := (boundary hw ew).sub ed
  rw [sub_sub_sub_cancel_right,← sq_pull] at q
  have b : Null (pull (base a).f (sq (n+1) 1 u)) := by
    rw [sq_pull]; exact fun x => (hb x).sq _ _
  letI : Nonempty (model a).carrier := ⟨(model a).pt⟩
  have g := ((hu.sq (n+1) 1).homotopy_iff (flat_homotopic a)).mp
    (flat_primitive (hg.sq _ _) b q hy)
  change Exact (pull id (sq (n+1) 1 u)) at g
  rwa [pull_id] at g

theorem cone (h : SqOneZero D n) (p : 0 < n) (a : D.Map E)
    (g : Vanishes E.carrier F₂ (n+1)) : SqOneZero (model a) (n+1) := by
  intro u
  obtain ⟨v,hv,lv,hg,hb,hd⟩ := reduce_bottom (a := a) u.closed u.dim
    (g _ (u.dim.pull _) (u.closed.pull (base a).f.continuous))
  change Exact (sq (n+1) 1 u.co)
  rw [← zero_value,congr (by omega) u.dim lv u.closed hv hd,zero_value]
  exact h.on_cone p hv lv hg hb

end SqOneZero

end Barratt.AS

end
