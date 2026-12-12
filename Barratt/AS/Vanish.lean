import Barratt.AS.Pasting
import Barratt.Topology.ExtendCollar

/-! A primitive with trivial restrictions to the collapsed faces gives
an actual primitive on the reduced suspension. We first deform a
neighborhood of each face into that face, compatibly at the corners. -/
noncomputable section
namespace Barratt.AS
open Filter Set Topology
open scoped unitInterval

variable {X Y R : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup R]

omit [TopologicalSpace Y] in
theorem Germ.local_pull {u : Co Y R} {x : X} {f g : X → Y}
    (h : Germ x (AS.pull f u)) (e : g =ᶠ[𝓝 x] f) : Germ x (AS.pull g u) := by
  obtain ⟨S,hS,hs⟩ := h
  refine ⟨S ∩ {z | g z = f z},inter_mem hS e,?_⟩
  intro l hl
  have he : l.map g = l.map f := List.map_congr_left (fun x hx => (hl x hx).2)
  rw [pull_apply,he]
  exact hs l fun x hx => (hl x hx).1

theorem Collapse.exact_of_pull [CompactSpace X] [CompactSpace Y] [T2Space Y]
    {q : C(X,Y)} {b : Y} (hq : Collapse q b)
    {v : Co Y R} (hb : Germ b v) {w : Co X R}
    (hw : Null (pull q v - d w)) (h : ∀ x, q x = b → Germ x w) : Exact v := by
  obtain ⟨z,hz,he⟩ := hq.descent h
  refine ⟨z,hq.null_of_pull (hb.sub hz.d) ?_⟩
  have hf := he.d
  rw [d_sub,d_pull] at hf
  have ha := hw.sub hf
  rw [sub_sub_sub_cancel_right] at ha
  exact ha

variable {D : Based}

def shave (c : PointCollar D) : C(D.carrier,D.carrier) :=
  ⟨fun x => c.move (x,1),by fun_prop⟩

theorem shave_base (c : PointCollar D) : shave c D.pt = D.pt := c.fixed _ rfl _

theorem shave_near (c : PointCollar D) : ∀ᶠ x in 𝓝 D.pt, shave c x = D.pt := by
  have h : c.cut D.pt ≠ 1 := by rw [c.zero _ rfl]; exact zero_ne_one
  filter_upwards [c.cut.continuous.continuousAt.preimage_mem_nhds
    (isOpen_compl_singleton.mem_nhds h)] with x hx
  exact c.final x hx

theorem shave_homotopic (c : PointCollar D) : (shave c).Homotopic (ContinuousMap.id _) :=
  ContinuousMap.Homotopic.symm
    ⟨{ toFun := fun p => c.move (p.2,p.1)
       continuous_toFun := by fun_prop
       map_zero_left := c.start
       map_one_left := fun _ => rfl }⟩

def expandEnd : C(I,I) := ⟨fun t => Collar.expand (t,1),by fun_prop⟩

theorem expand_near (t : I) (ht : t = 0 ∨ t = 1) :
    ∀ᶠ x in 𝓝 t, expandEnd x = t := by
  rcases ht with rfl | rfl
  · filter_upwards [(isOpen_lt
      (show Continuous fun t : I => (t:ℝ) by fun_prop)
      (continuous_const (y := (1/4:ℝ)))).mem_nhds (x := (0:I)) (by norm_num)] with x hx
    exact Collar.expand_left_end x (le_of_lt (show (x:ℝ) < 1/4 from hx))
  · filter_upwards [(isOpen_lt (continuous_const (y := (3/4:ℝ)))
      (show Continuous fun t : I => (t:ℝ) by fun_prop)).mem_nhds (x := (1:I))
        (by norm_num)] with x hx
    exact Collar.expand_right_end x (le_of_lt (show 3/4 < (x:ℝ) from hx))

def moveCylinder (c : PointCollar D) : C(I × D.carrier,I × D.carrier) :=
  ⟨Prod.map expandEnd (shave c),expandEnd.continuous.prodMap (shave c).continuous⟩

theorem sus_primitive [CompactSpace D.carrier] [T2Space D.carrier]
    (c : PointCollar D) {v : Co D.sus.carrier R} (hv : Closed v) (hb : Germ D.sus.pt v)
    {w : Co (I × D.carrier) R} (hw : Null (pull D.meridian v - d w))
    (hends : ∀ t : I, t = 0 ∨ t = 1 → Null (pull (Prod.mk t) w))
    (hside : Null (pull (fun t => (t,D.pt)) w)) : Exact v := by
  letI := D.sus_compact
  letI := D.sus_t2
  have h : Exact (pull (shave c.sus) v) := by
    refine (sus_collapse D).exact_of_pull
      (Germ.pull (f := shave c.sus) (by rw [shave_base]; exact hb) (shave _).continuous.continuousAt)
      (w := pull (moveCylinder c) w) ?_ ?_
    · rw [d_pull]
      have he : shave c.sus ∘ D.meridian = D.meridian ∘ moveCylinder c := rfl
      rw [pull_pull,he,← pull_pull]
      exact hw.pull (moveCylinder c).continuous
    · rintro ⟨t,x⟩ he
      have ht := (D.meridian_eq_base_iff t x).mp he
      by_cases endpt : t = 0 ∨ t = 1
      · let f : C(I × D.carrier,D.carrier) := ⟨fun p => shave c p.2,by fun_prop⟩
        have h₀ := (hends t endpt).pull f.continuous (t,x)
        rw [pull_pull] at h₀
        apply h₀.local_pull
        filter_upwards [(continuous_fst.tendsto (t,x)).eventually
          (expand_near t endpt)] with z hz
        exact Prod.ext hz rfl
      · have hx : x = D.pt := by tauto
        subst x
        let f : C(I × D.carrier,I) := ⟨fun p => expandEnd p.1,by fun_prop⟩
        have h₀ := hside.pull f.continuous (t,D.pt)
        rw [pull_pull] at h₀
        apply h₀.local_pull
        filter_upwards [(continuous_snd.tendsto (t,D.pt)).eventually
          (shave_near c)] with z hz
        exact Prod.ext rfl hz
  have he := (hv.homotopy_iff (shave_homotopic c.sus)).mp h
  exact (show pull id v = v from pull_id v) ▸ (show Exact (pull id v) from he)

end Barratt.AS

end

/-! Exactness on the suspension from vanishing one degree below on
its equator. The primitive on the cylinder is first made zero along
the bottom and the basepoint line, then corrected at the top. -/
noncomputable section
namespace Barratt.AS
open Filter Set Topology
open scoped unitInterval

variable {X Y T R : Type} [AddCommGroup R]

theorem pull_sub (f : X → Y) (u v : Co Y R) : pull f (u-v) = pull f u - pull f v := rfl
@[simp] theorem pull_zero (f : X → Y) : pull f (0 : Co Y R) = 0 := rfl

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]

def Vanishes (X R : Type) [TopologicalSpace X] [AddCommGroup R] (n : ℕ) :=
  ∀ u : Co X R, Len (n+1) u → Closed u → Exact u

theorem Null.const {u : Co Y R} {b : Y} (hb : Germ b u) :
    Null (AS.pull (fun _ : X => b) u) := fun x => Germ.pull (f := fun _ : X => b) (x := x) hb continuous_const.continuousAt

theorem face_closed {q : C(X,Y)} {v : Co Y R} {b : Y} (hb : Germ b v)
    {w : Co X R} (hw : Null (pull q v - d w)) (s : C(T,X)) (h : ∀ t, q (s t) = b) :
    Closed (pull s w) := by
  have e := hw.pull s.continuous
  rw [pull_sub,pull_pull,show q ∘ s = fun _ => b from funext h] at e
  have a := (Null.const hb).sub e
  rw [sub_sub_cancel] at a
  unfold Closed
  rw [d_pull]
  exact a

theorem correct {v w : Co X R} (hw : Null (v - d w)) (s : C(T,X)) (r : C(X,T))
    (hs : Closed (pull s w)) : Null (v - d (w - pull r (pull s w))) := by
  rw [d_sub,d_pull,sub_sub_eq_add_sub,add_sub_right_comm]
  exact hw.add (Null.pull hs r.continuous)

variable {D : Based} {n : ℕ}

def side (D : Based) : C(I,I × D.carrier) := ⟨fun t => (t,D.pt),by fun_prop⟩
def endAt (D : Based) (t : I) : C(D.carrier,I × D.carrier) :=
  ⟨Prod.mk t,by fun_prop⟩

theorem cylinder_exact [CompactSpace D.carrier] {v : Co D.sus.carrier R}
    (hv : Closed v) : Exact (pull D.meridian v) := by
  let f : C(I × D.carrier,D.sus.carrier) := ContinuousMap.const _ D.sus.pt
  have h : f.Homotopic D.meridian := by
    refine ⟨{ toFun := fun p => D.meridian (p.1 * p.2.1,p.2.2)
              continuous_toFun := by fun_prop
              map_zero_left := ?_, map_one_left := ?_ }⟩
    · intro p
      rw [zero_mul]
      exact D.meridian_base _ _ (.inl rfl)
    · intro p
      rw [one_mul]
  exact (hv.homotopy_iff h).mp (hv.constant D.sus.pt)

theorem cylinder_primitive [CompactSpace D.carrier] {v : Co D.sus.carrier R}
    (hv : Closed v) (hb : Germ D.sus.pt v) (hl : Len (n+1) v) :
    ∃ w : Co (I × D.carrier) R, Len n w ∧ Null (pull D.meridian v - d w) ∧
      pull (endAt D 0) w = 0 ∧ pull (side D) w = 0 := by
  obtain ⟨a,ha,ea⟩ := (cylinder_exact hv).primitive (hl.pull D.meridian)
  let r : C(I × D.carrier,D.carrier) := ⟨Prod.snd,continuous_snd⟩
  let s : C(I × D.carrier,I) := ⟨Prod.fst,continuous_fst⟩
  let u := a - pull r (pull (endAt D 0) a)
  have hu : Len n u := ha.sub ((ha.pull _).pull _)
  have eu : Null (pull D.meridian v - d u) :=
    correct ea _ r (face_closed hb ea (endAt D 0) (fun _ => D.meridian_base _ _ (.inl rfl)))
  have uz : pull (endAt D 0) u = 0 := by
    unfold u
    rw [pull_sub,pull_pull (endAt D 0)]
    change pull (endAt D 0) a - pull id (pull (endAt D 0) a) = 0
    rw [pull_id,sub_self]
  refine ⟨u - pull s (pull (side D) u),hu.sub ((hu.pull _).pull _),
    correct eu _ s (face_closed hb eu (side D)
      (fun _ => D.meridian_base _ _ (.inr (.inr rfl)))),?_,?_⟩
  · rw [pull_sub,uz,pull_pull,pull_pull]
    have h : (side D ∘ s ∘ endAt D 0) = endAt D 0 ∘ (fun _ => D.pt) := rfl
    rw [h,← pull_pull,uz,pull_zero,sub_zero]
  · rw [pull_sub,pull_pull (side D)]
    change pull (side D) u - pull id (pull (side D) u) = 0
    rw [pull_id,sub_self]

theorem top_correct {w : Co (I × D.carrier) R}
    (hz : pull (endAt D 0) w = 0) (hs : pull (side D) w = 0)
    (ht : Exact (pull (endAt D 1) w)) :
    ∃ z, d z = d w ∧ (∀ t : I, t = 0 ∨ t = 1 → Null (pull (Prod.mk t) z)) ∧
      Null (pull (side D) z) := by
  obtain ⟨a,ha⟩ := ht
  let k : D.carrier → D.carrier := fun _ => D.pt
  let g := a - pull k a
  have gn : g [] = 0 := sub_self _
  have ge : Null (pull (endAt D 1) w - d g) := by
    have e := ha.pull (show Continuous k from continuous_const)
    rw [pull_sub,pull_pull,show (endAt D 1 ∘ k) = side D ∘ (fun _ => (1:I)) from rfl,
      ← pull_pull,hs,pull_zero] at e
    unfold g
    rw [d_sub,d_pull]
    have h := ha.sub e
    rwa [sub_sub_sub_comm,sub_zero] at h
  have gs : pull (side D) (ramp g) = 0 := by
    unfold ramp
    rw [gate_pull,pull_pull]
    have h : pull (Prod.snd ∘ side D) g = 0 := by
      unfold g
      rw [pull_sub,pull_pull,show k ∘ Prod.snd ∘ side D = Prod.snd ∘ side D from rfl,sub_self]
    rw [h]
    funext l
    simp [gate]
  refine ⟨w - d (ramp g),by rw [d_sub,d_d,sub_zero],?_,?_⟩
  · rintro t (rfl | rfl)
    · change Null (pull (endAt D 0) _)
      rw [pull_sub,hz,← d_pull,show pull (endAt D 0) (ramp g) = 0 from ramp_zero gn,d_zero,sub_zero]
      exact Null.zero
    · change Null (pull (endAt D 1) _)
      rw [pull_sub,← d_pull,show pull (endAt D 1) (ramp g) = g from ramp_one g]
      exact ge
  · rw [pull_sub,hs,← d_pull,gs,d_zero,sub_zero]
    exact Null.zero

theorem sus_vanish [CompactSpace D.carrier] [T2Space D.carrier] (c : PointCollar D)
    (ha : Vanishes D.carrier R n) {v : Co D.sus.carrier R}
    (hl : Len (n+2) v) (hv : Closed v) (hb : Germ D.sus.pt v) : Exact v := by
  obtain ⟨w,hw,he,hz,hs⟩ := cylinder_primitive hv hb hl
  have ht := ha _ (hw.pull (endAt D 1))
    (face_closed hb he (endAt D 1) (fun _ => D.meridian_base _ _ (.inr (.inl rfl))))
  obtain ⟨z,hz',h₁,h₂⟩ := top_correct hz hs ht
  exact sus_primitive c hv hb (w := z) (by rwa [hz']) h₁ h₂

end Barratt.AS

end

section

/-! Vanishing in degrees below the number of reduced suspensions. -/
namespace Barratt.AS
open Filter Set Topology
open scoped unitInterval

variable {X Y R : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup R]

theorem vanish_zero [PreconnectedSpace X] [Nonempty X] : Vanishes X R 0 := by
  intro u hu hc
  let f : X → R := fun x => u [x]
  have he (x y : X) : f x = f y := by
    refine isPreconnected_univ.induction₂ (fun a b => f a = f b) ?_
      (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) (mem_univ x) (mem_univ y)
    intro a _
    rw [nhdsWithin_univ]
    obtain ⟨S,hS,hs⟩ := hc a
    filter_upwards [hS] with b hb
    have e := hs [a,b] (by simp [mem_of_mem_nhds hS,hb])
    simp only [d_cons,d_nil,front_apply,sub_zero] at e
    exact (sub_eq_zero.mp e).symm
  let w : Co X R := fun l => if l = [] then f (Classical.arbitrary X) else 0
  have hw : Len 0 w := by
    intro l hl
    have hn : l ≠ [] := by simpa using hl
    exact if_neg hn
  have e : u = d w := by
    funext l
    by_cases h : l.length = 1
    · rcases l with _|⟨x,_|⟨y,l⟩⟩ <;> try simp at h
      rw [d_cons,d_nil,sub_zero]
      exact he x (Classical.arbitrary X)
    · rw [hu l h,hw.d l h]
  rw [e]
  exact Exact.d _

theorem Vanishes.homeo {n : ℕ} (h : Vanishes X R n) (e : Y ≃ₜ X) : Vanishes Y R n := by
  intro u hu hc
  have hh := (h (pull e.symm u) (hu.pull _) (hc.pull e.symm.continuous)).pull e.continuous
  rwa [pull_pull,show (e.symm ∘ e) = id from funext e.symm_apply_apply,pull_id] at hh

variable {D : Based} [CompactSpace D.carrier] [T2Space D.carrier] {n : ℕ}

theorem Vanishes.sus (h : Vanishes D.carrier R n) (c : PointCollar D) :
    Vanishes D.sus.carrier R (n+1) := by
  intro u hu hc
  let v := u - d (front D.sus.pt u)
  have hv : Len (n+2) v := hu.sub (hu.front D.sus.pt).d
  have hw : Closed v := hc.sub (Exact.d _).closed
  have hb : Germ D.sus.pt v := by
    obtain ⟨S,hS,hs⟩ := hc D.sus.pt
    exact ⟨S,hS,fun l hl => hs (D.sus.pt::l)
      (List.forall_mem_cons.mpr ⟨mem_of_mem_nhds hS,hl⟩)⟩
  have he := (sus_vanish c h hv hw hb).add (Exact.d (front D.sus.pt u))
  rwa [show v + d (front D.sus.pt u) = u from sub_add_cancel _ _] at he

theorem susp_vanish (c : PointCollar D) (k : ℕ) (h : n < k) :
    Vanishes (D.susp k).carrier R n := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    letI := D.susp_compact k
    letI := D.susp_t2 k
    cases n with
    | zero =>
      letI := (D.susp k).sus_pathConnected
      exact vanish_zero (X := (D.susp k).sus.carrier)
    | succ n => exact (ih (n := n) (by omega)).sus (c.susp k)

end Barratt.AS

end
