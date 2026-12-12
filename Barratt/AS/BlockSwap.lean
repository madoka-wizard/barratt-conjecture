import Barratt.AS.Unroll
import Barratt.AS.Cup.Swap

/-! Permuting the cubical coordinates on either domain or range
contributes the sign of the permutation. -/
noncomputable section
namespace Barratt.AS.Frame
open CubeMap Function
open scoped unitInterval

variable {J : Type} {P D T : Based} {n : ℕ} {R : Type} [Ring R]
variable (b : Frame J P T) (u : Red D R n)

def read (w : Window J P D) : Value T.carrier R :=
  back (b.act w).f (value u.co)

theorem read_post {E : Based} (w : Window J P E) (f : E.Map D) :
    b.read u (w.post f) = back (b.act w).f (back f.f (value u.co)) := by
  rw [read,back_value,b.post,← pull_pull]; rfl

theorem read_null {w : Window J P D} (h : ∀ t p, w.eval (t,p) = D.pt) :
    b.read u w = 0 := by
  apply back_const (b := D.pt) _ u.closed
  intro x; obtain ⟨t,p,e⟩ := b.atPoint x
  rw [e]; exact h t p

theorem read_paste [T1Space D.carrier] {w v z : Window J P D}
    (h : ∀ t p, (z.eval (t,p) = w.eval (t,p) ∧ v.eval (t,p) = D.pt) ∨
      (z.eval (t,p) = v.eval (t,p) ∧ w.eval (t,p) = D.pt)) :
    b.read u z = b.read u w + b.read u v := by
  simp only [read,back_value,← map_add]
  apply Null.eq_value
  apply paste (b.act w).f.continuous (b.act v).f.continuous (b.act z).f.continuous u.base
  intro x
  obtain ⟨t,p,e⟩ := b.atPoint x
  rw [e,e,e]; exact h t p

variable [CompactSpace T.carrier]

theorem read_hom {w z : Window J P D} (h : C(I × ((J → I) × P.carrier),D.carrier))
    (h₀ : ∀ t p, h (0,t,p) = w.eval (t,p)) (h₁ : ∀ t p, h (1,t,p) = z.eval (t,p))
    (hs : ∀ s t, t ∈ Cube.boundary J → ∀ p, h (s,t,p) = D.pt)
    (hp : ∀ s t, h (s,t,P.pt) = D.pt) :
    b.read u w = b.read u z :=
  u.closed.back (b.homotopy h h₀ h₁ hs hp)

variable [Nonempty J] [Fintype J] (w : Window J P D)

theorem read_congr {f g : Rep J (sphere J)} (he : cl f = cl g) :
    b.read u (w.pre f) = b.read u (w.pre g) := by
  obtain ⟨H⟩ := (show GenLoop.Homotopic f g from Quotient.exact he)
  let h : C(I × ((J → I) × P.carrier),D.carrier) :=
    ⟨fun z => w.rolled (H (z.1,z.2.1),z.2.2),by fun_prop⟩
  apply b.read_hom u h
  · intro t p; simp only [h,ContinuousMap.coe_mk,H.apply_zero]; rfl
  · intro t p; simp only [h,ContinuousMap.coe_mk,H.apply_one]; rfl
  · intro s t ht p
    change w.rolled (H (s,t),p) = _
    rw [H.eq_fst s ht,f.property _ ht,w.rolled_side]
  · exact fun _ _ => w.rolled_point _

variable [DecidableEq J] [T1Space D.carrier]

theorem read_trans (f g : Rep J (sphere J)) (i : J) :
    b.read u (w.pre (GenLoop.transAt i f g)) = b.read u (w.pre f) + b.read u (w.pre g) := by
  let a := GenLoop.transAt i f GenLoop.const
  let c := GenLoop.transAt i GenLoop.const g
  have ha : cl a = cl f :=
    (HomotopyGroup.mul_spec (i := i) (p := GenLoop.const) (q := f)).symm.trans (one_mul _)
  have hc : cl c = cl g :=
    (HomotopyGroup.mul_spec (i := i) (p := g) (q := GenLoop.const)).symm.trans (mul_one _)
  rw [← b.read_congr u w ha,← b.read_congr u w hc]
  apply b.read_paste u
  intro t p
  let r (g : Rep J (sphere J)) := w.rolled (g t,p)
  change (r (GenLoop.transAt i f g) = r a ∧ r c = D.pt) ∨
    (r (GenLoop.transAt i f g) = r c ∧ r a = D.pt)
  simp only [r,a,c,GenLoop.transAt,GenLoop.coe_copy]
  split
  · exact .inl ⟨rfl,w.rolled_side _⟩
  · exact .inr ⟨rfl,w.rolled_side _⟩

theorem read_inv {f : Rep J (sphere J)} (h : cl f = (cl universal)⁻¹) :
    b.read u (w.pre f) = -b.read u w := by
  let i := Classical.arbitrary J
  have he : cl (GenLoop.transAt i f universal) = cl GenLoop.const := by
    refine (HomotopyGroup.mul_spec (i := i) (p := universal) (q := f)).symm.trans ?_
    change cl universal * cl f = 1
    rw [h,mul_inv_cancel]
  have e := b.read_congr u w he
  rw [b.read_trans u w,w.pre_universal,b.read_null u (w := w.pre GenLoop.const)
    (fun _ _ => w.rolled_side _)] at e
  exact eq_neg_of_add_eq_zero_left e

theorem read_perm (e : Equiv.Perm J) :
    b.read u (w.pre (Permute.pre e universal)) =
    if Equiv.Perm.sign e = 1 then b.read u w else -b.read u w := by
  have h := Permute.sign_rule (fun i j hij g => Turn.swap_class i j hij g) e
    (universal (N := J))
  split
  · rw [if_pos ‹_›] at h; rw [b.read_congr u w h,w.pre_universal]
  · rw [if_neg ‹_›] at h; exact b.read_inv u w h

end Barratt.AS.Frame

end

/-! Simultaneous relabelling of evaluation times and meridian times.
The two orientation signs cancel, for arbitrary coefficients. -/
noncomputable section
namespace Barratt.AS
open CubeMap Slot Function
open scoped unitInterval

variable {n : ℕ} [NeZero n] {D E P T : Based}
attribute [local instance] Based.susp_compact Based.susp_t2

namespace Window

def reindex (w : Window (Fin n) P D) (e : Equiv.Perm (Fin n)) :=
  w.pre (Permute.pre e universal)

theorem reindex_eval (w : Window (Fin n) P D) (e : Equiv.Perm (Fin n))
    (t : Fin n → I) (p : P.carrier) : (w.reindex e).eval (t,p) = w.eval (t ∘ e,p) := rfl

end Window

namespace Frame

variable [CompactSpace D.carrier] [T2Space D.carrier]

def permute (D : Based) [CompactSpace D.carrier] [T2Space D.carrier]
    (e : Equiv.Perm (Fin n)) : (D.susp n).Map (D.susp n) :=
  (susp D n).act ((susWindow D n).reindex e)

theorem permute_time (e : Equiv.Perm (Fin n)) (t : Fin n → I) (x : D.carrier) :
    (permute D e).f (suspended D n (t,x)) = suspended D n (t ∘ e,x) :=
  unroll_eval _ ((susWindow D n).reindex e) _ _

variable {R : Type} [Ring R] {k : ℕ}

theorem permute_value (u : Red (D.susp n) R k) (e : Equiv.Perm (Fin n)) :
    back (permute D e).f (value u.co) =
      if Equiv.Perm.sign e = 1 then value u.co else -value u.co := by
  have he := (susp D n).read_perm u (susWindow D n) e
  have hi : (susp D n).read u (susWindow D n) = value u.co := by
    rw [read,back_value,unroll_id,pull_id]
  rw [hi] at he
  exact he

variable (b : Frame (Fin n) P T)

def relabel (w : Window (Fin n) P (E.susp n)) (e : Equiv.Perm (Fin n))
    (p : E.Map D) : Window (Fin n) P (D.susp n) :=
  ((w.post (Based.suspMap p n)).post (permute D e⁻¹)).reindex e

theorem relabel_eval (w : Window (Fin n) P (E.susp n)) (e : Equiv.Perm (Fin n))
    (p : E.Map D) (t : Fin n → I) (x : P.carrier) :
    (relabel w e p).eval (t,x) =
      (permute D e⁻¹).f ((Based.suspMap p n).f (w.eval (t ∘ e,x))) := rfl

theorem read_relabel [CompactSpace T.carrier] (u : Red (D.susp n) R k)
    (w : Window (Fin n) P (E.susp n)) (e : Equiv.Perm (Fin n)) (p : E.Map D) :
    b.read u (relabel w e p) = b.read u (w.post (Based.suspMap p n)) := by
  rw [relabel,Window.reindex,b.read_perm,b.read_post _ _ (permute D e⁻¹),permute_value]
  have hs : Equiv.Perm.sign e⁻¹ = 1 ↔ Equiv.Perm.sign e = 1 := by rw [map_inv,inv_eq_one]
  rw [if_congr hs rfl rfl]
  split <;> simp only [map_neg,neg_neg,read]

end Frame
end Barratt.AS

end

/-! Transporting a signed cohomology comparison through suspension. -/
noncomputable section
namespace Barratt.AS
open scoped unitInterval

variable {D E : Based} {R : Type} [Ring R]
  [CompactSpace D.carrier] [T2Space D.carrier]
  [CompactSpace E.carrier] [T2Space E.carrier] {n : ℕ}

attribute [local instance] Based.sus_compact Based.sus_t2 Based.susp_compact Based.susp_t2

theorem sus_exact_raw {u : Co D.carrier R} {v : Co D.sus.carrier R}
    (hu : Germ D.pt u) (hv : Germ D.sus.pt v)
    (h : Null (pull D.meridian v - raiseCo u)) (e : Exact u) : Exact v := by
  obtain ⟨w,hw,he⟩ := e.based_primitive hu
  apply (sus_collapse D).exact_of_pull hv (w := -raiseCo w)
  · have a := he.raiseCo
    rw [raise_sub] at a
    rw [d_neg,raise_d,neg_neg]
    exact h.chain a
  · intro x hx; exact (raise_support hw x hx).neg

theorem sus_exact_minus (u v : Red D R n) (he : Exact (u.co - -v.co)) :
    Exact (u.sus.co - -v.sus.co) := by
  apply sus_exact_raw (u.base.sub v.base.neg) (u.sus.base.sub v.sus.base.neg) _ he
  rw [pull_sub,pull_neg,raise_sub,raise_neg]
  exact u.raise_pull.minus v.raise_pull.neg_both

theorem susp_exact_minus (u v : Red D R n) (he : Exact (u.co - -v.co)) (k : ℕ) :
    Exact ((u.susp k).co - -(v.susp k).co) := by
  induction k with
  | zero => exact he
  | succ k ih => exact sus_exact_minus (u.susp k) (v.susp k) ih

theorem back_minus (u : Red E R n) (v : Red D R n) (f : D.Map E)
    (h : Exact (pull f.f u.co - -v.co)) (k : ℕ) :
    back (Based.suspMap f k).f (value (u.susp k).co) = - value (v.susp k).co := by
  have e := Red.susp_restrict f u (Red.pre f u) (Null.myself _) k
  rw [back_value,e.eq_value,← map_neg]
  exact eq_value.mpr (susp_exact_minus _ _ h _)

end Barratt.AS

end

/-! Cup commutativity with a primitive supported off a specified
subset, including left and right cup factors. -/
noncomputable section
namespace Barratt.AS

variable {X R : Type} [Ring R] {n m : ℕ} {u v : Co X R}

theorem twist_twice (u : Co X R) : twist (twist u) = u := by
  funext l; simp only [twist_apply]; split <;> simp

theorem roll_even (v : Co X R) (k : ℕ) : (twist^[2*k]) v = v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,Function.iterate_add_apply,Function.iterate_succ_apply',
      Function.iterate_succ_apply',Function.iterate_zero_apply,twist_twice,ih]

theorem roll_odd (v : Co X R) (k : ℕ) : (twist^[2*k+1]) v = twist v := by
  rw [Function.iterate_succ_apply',roll_even]

theorem cup_right_neg (u v : Co X R) : cup u (-v) = -cup u v := by
  simpa only [zero_sub,cup_zero] using cup_sub_right u 0 v

variable [TopologicalSpace X] {S T : X → Prop}

def Away (S : X → Prop) (a : Co X R) :=
  ∃ w, Null (a - d w) ∧ w [] = 0 ∧ ∀ x, S x → Germ x w

namespace Away
theorem limit (h : Away S u) (he : ∀ x, T x → S x) : Away T u := by
  obtain ⟨w,hw,hb,hg⟩ := h
  exact ⟨w,hw,hb,fun x hx => hg x (he x hx)⟩

theorem left [Nonempty X] (h : Away S v) (hu : Closed u) :
    Away (fun x => Germ x u ∨ S x) (cup u v) := by
  obtain ⟨w,hw,hb,hg⟩ := h
  refine ⟨cup (twist u) w,?_,rfl,?_⟩
  · rw [d_cup _ _ hb,twist_twice,d_twist,
      show twist u [] = 0 by rw [twist_apply,hu.nil]; simp,scale_zero,sub_zero,
      add_comm,← sub_sub,← cup_sub_right]
    exact (hw.cup_right _).sub ((Null.twist hu).neg.cup_left _)
  · rintro x (hx|hx)
    · exact hx.twist.cup_left _
    · exact (hg x hx).cup_right _

theorem right [Nonempty X] (h : Away S u) (hv : Closed v) :
    Away (fun x => S x ∨ Germ x v) (cup u v) := by
  obtain ⟨w,hw,hb,hg⟩ := h
  refine ⟨cup w v,?_,rfl,?_⟩
  · rw [d_cup _ _ hv.nil,hb,scale_zero,sub_zero,← sub_sub,← cup_sub]
    exact (hw.cup_left _).sub (Null.cup_right hv _)
  · rintro x (hx|hx)
    · exact (hg x hx).cup_left _
    · exact hx.cup_right _

theorem chain {w : Co X R} (h : Away S (u-v)) (k : Away S (v-w)) :
    Away S (u-w) := by
  obtain ⟨a,ha,h₀,h₁⟩ := h
  obtain ⟨b,hb,h₂,h₃⟩ := k
  refine ⟨a+b,?_,by rw [Pi.add_apply,h₀,h₂,add_zero],fun x hx => (h₁ x hx).add (h₃ x hx)⟩
  have e := ha.add hb
  rwa [sub_add_sub_comm,sub_add_sub_cancel,← d_add] at e

theorem neg (h : Away S u) : Away S (-u) := by
  obtain ⟨a,ha,h₀,h₁⟩ := h
  exact ⟨-a,by rw [d_neg,neg_sub_neg]; exact ha.flip,by rw [Pi.neg_apply,h₀,neg_zero],
    fun x hx => (h₁ x hx).neg⟩

theorem change (h : Away S u) (e : Null (v-u)) : Away S v := by
  obtain ⟨a,ha,h₀,h₁⟩ := h
  exact ⟨a,e.chain ha,h₀,h₁⟩

end Away
end Barratt.AS

namespace Barratt.AS
variable {X R : Type} [CommRing R] [TopologicalSpace X]
  {n m : ℕ} {u v : Co X R}

theorem exchange_odd (hu : Len (n+2) u) (hv : Len (m+1) v)
    (h : Closed u) (k : Closed v) (p : (n+1)%2 = 1) (q : m%2 = 1) :
    Away (fun x => Germ x u ∨ Germ x v) (cup u v - -cup v u) := by
  have he := commute_cup hu h k hv.nil
  have e : (twist^[n+1]) v = -v := by
    exact (show (twist^[n+1]) v = twist v by
      have hh : n+1 = 2*(n/2)+1 := by omega
      rw [hh,roll_odd]).trans (hv.twist_odd q)
  rw [commCup,e,cup_neg] at he
  refine ⟨interchange n u v,he,rfl,?_⟩
  rintro x (hx|hx)
  · exact hx.inter_left _ _
  · exact hx.inter_right _ _

theorem exchange_even (hu : Len (n+2) u) (hv : Len (m+1) v)
    (h : Closed u) (k : Closed v) (q : m%2 = 0) :
    Away (fun x => Germ x u ∨ Germ x v) (cup u v - cup v u) := by
  have he := commute_cup hu h k hv.nil
  have e : (twist^[n+1]) v = v := Function.iterate_fixed (hv.twist_even q) _
  rw [commCup,e] at he
  refine ⟨interchange n u v,he,rfl,?_⟩
  rintro x (hx|hx)
  · exact hx.inter_left _ _
  · exact hx.inter_right _ _

end Barratt.AS

end

section

/-! The three signed reorderings needed for the word dcab in
balanced order. The primitive is supported off all four faces. -/
namespace Barratt.AS
variable {X R : Type} [CommRing R] [TopologicalSpace X] [Nonempty X]

def prodFour (b c a z : Co X R) := cup (cup b c) (cup a z)

structure Row (b c a z : Co X R) : Prop where
  lb : Len 25 b
  lc : Len 28 c
  la : Len 24 a
  lz : Len 29 z
  hb : Closed b
  hc : Closed c
  ha : Closed a
  hz : Closed z

namespace Row

variable {b c a z : Co X R} (h : Row b c a z)

def faces (b c a z : Co X R) (x : X) :=
  Germ x b ∨ Germ x c ∨ Germ x a ∨ Germ x z

include h in
theorem second :
    Away (faces b c a z) (prodFour b c a z - -prodFour b a z c) := by
  have e := exchange_odd h.lc (cup_len_aux 23 28 h.la h.lz) h.hc
    (h.ha.cup_closed h.hz) rfl rfl
  have f := (e.left h.hb).limit (T := faces b c a z) (by
    rintro x (hb|hc|ha|hz)
    · exact .inl hb
    · exact .inr (.inl hc)
    · exact .inr (.inr (ha.cup_left _))
    · exact .inr (.inr (hz.cup_right _)))
  rw [cup_sub_right,cup_right_neg] at f
  simpa only [prodFour,cup_assoc] using f

include h in
theorem first :
    Away (faces b c a z) (prodFour b c a z - -prodFour b z a c) := by
  apply h.second.chain
  have e := exchange_even h.la h.lz h.ha h.hz rfl
  have f := ((e.left h.hb).right h.hc).limit (T := faces b c a z) (by
    rintro x (hb|hc|ha|hz)
    · exact .inl (.inl hb)
    · exact .inr hc
    · exact .inl (.inr (.inl ha))
    · exact .inl (.inr (.inr hz)))
  rw [cup_sub_right,cup_sub] at f
  have g := f.neg
  rw [neg_sub] at g
  rw [neg_sub_neg]
  simpa only [prodFour,cup_assoc] using g

include h in
theorem third :
    Away (faces b c a z) (prodFour b c a z - -prodFour z a b c) := by
  have e := exchange_odd (cup_len_aux 24 27 h.lb h.lc) (cup_len_aux 23 28 h.la h.lz)
    (h.hb.cup_closed h.hc) (h.ha.cup_closed h.hz) rfl rfl
  apply (e.limit (T := faces b c a z) (by
    rintro x (hb|hc|ha|hz)
    · exact .inl (hb.cup_left _)
    · exact .inl (hc.cup_right _)
    · exact .inr (ha.cup_left _)
    · exact .inr (hz.cup_right _))).chain
  have g := exchange_even h.la h.lz h.ha h.hz rfl
  have f := (g.right (h.hb.cup_closed h.hc)).limit (T := faces b c a z) (by
    rintro x (hb|hc|ha|hz)
    · exact .inr (hb.cup_left _)
    · exact .inr (hc.cup_right _)
    · exact .inl (.inl ha)
    · exact .inl (.inr hz))
  rw [cup_sub] at f
  rw [neg_sub_neg]
  simpa only [neg_sub,prodFour] using f.neg

end Row
end Barratt.AS

end
