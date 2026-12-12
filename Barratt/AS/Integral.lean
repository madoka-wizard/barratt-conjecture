import Barratt.AS.Letters

/-! Change of coefficients for supported Alexander–Spanier cochains.
It commutes with the augmented differential and with external products. -/
noncomputable section
namespace Barratt.AS

variable {X Y R S T : Type} [Ring R] [Ring S] [Ring T]

def coeff (φ : R →+* S) (u : Co X R) : Co X S := fun l => φ (u l)
@[simp] theorem coeff_apply (φ : R →+* S) (u : Co X R) (l : List X) :
    coeff φ u l = φ (u l) := rfl
theorem coeff_pull (φ : R →+* S) (f : X → Y) (u : Co Y R) :
    coeff φ (pull f u) = pull f (coeff φ u) := rfl
theorem coeff_comp (φ : R →+* S) (ψ : S →+* T) (u : Co X R) :
    coeff ψ (coeff φ u) = coeff (ψ.comp φ) u := rfl
theorem coeff_add (φ : R →+* S) (u v : Co X R) :
    coeff φ (u+v) = coeff φ u + coeff φ v := funext fun _ => map_add φ _ _
theorem coeff_sub (φ : R →+* S) (u v : Co X R) :
    coeff φ (u-v) = coeff φ u - coeff φ v := funext fun _ => map_sub φ _ _
theorem coeff_neg (φ : R →+* S) (u : Co X R) :
    coeff φ (-u) = -coeff φ u := funext fun _ => map_neg φ _
theorem coeff_nsmul (φ : R →+* S) (u : Co X R) (n : ℕ) :
    coeff φ (n • u) = n • coeff φ u := funext fun _ => map_nsmul φ _ _

theorem coeff_d (φ : R →+* S) (u : Co X R) : coeff φ (d u) = d (coeff φ u) := by
  funext l
  induction l generalizing u with
  | nil => exact map_zero φ
  | cons x l ih =>
    have e : front x (coeff φ u) = coeff φ (front x u) := rfl
    rw [coeff_apply,d_cons,map_sub,d_cons,e,← ih]; rfl

theorem coeff_cup (φ : R →+* S) (u v : Co X R) :
    coeff φ (cup u v) = cup (coeff φ u) (coeff φ v) := by
  funext l
  induction l generalizing u with
  | nil => exact map_zero φ
  | cons x l ih =>
    have e : front x (coeff φ u) = coeff φ (front x u) := rfl
    rw [coeff_apply,cup_cons,map_add,map_mul,cup_cons,e,← ih]; rfl

theorem coeff_cross (φ : R →+* S) (u : Co X R) (v : Co Y R) :
    coeff φ (cross u v) = cross (coeff φ u) (coeff φ v) :=
  coeff_cup φ (pull Prod.fst u) (pull Prod.snd v)

theorem coeff_gate (φ : R →+* S) (A : Set X) (u : Co X R) :
    coeff φ (gate A u) = gate A (coeff φ u) := by
  funext l
  simp [gate,apply_ite φ]

theorem coeff_rise (φ : R →+* S) (u : Co X R) : coeff φ (rise u) = rise (coeff φ u) := by
  rw [rise,ramp,coeff_d,coeff_gate]; rfl

variable {u : Co X R} {n : ℕ}

theorem Len.coeff (h : Len n u) (φ : R →+* S) : Len n (AS.coeff φ u) :=
  fun l hl => by simp [h _ hl]

variable [TopologicalSpace X]

theorem Germ.coeff {x : X} (h : Germ x u) (φ : R →+* S) : Germ x (AS.coeff φ u) := by
  obtain ⟨A,hA,h⟩ := h
  exact ⟨A,hA,fun l hl => by simp [h l hl]⟩
theorem Null.coeff (h : Null u) (φ : R →+* S) : Null (AS.coeff φ u) :=
  fun x => (h x).coeff φ
theorem Closed.coeff (h : Closed u) (φ : R →+* S) : Closed (AS.coeff φ u) := by
  unfold Closed; rw [← coeff_d]; exact Null.coeff h _
theorem Exact.coeff (h : Exact u) (φ : R →+* S) : Exact (AS.coeff φ u) := by
  obtain ⟨v,hv⟩ := h
  exact ⟨AS.coeff φ v,by rw [← coeff_d,← coeff_sub]; exact hv.coeff _⟩

namespace Red
variable {D E : Based} {m : ℕ}

def change (φ : R →+* S) (u : Red D R n) : Red D S n :=
  ⟨coeff φ u.co,u.dim.coeff φ,u.closed.coeff φ,u.base.coeff φ⟩

theorem pre_change (φ : R →+* S) (f : D.Map E) (u : Red E R n) :
    change φ (pre f u) = pre f (change φ u) := rfl

variable [CompactSpace D.carrier] [T2Space D.carrier]

theorem change_sus (φ : R →+* S) (u : Red D R n) :
    Null ((change φ u.sus).co - (change φ u).sus.co) := by
  letI := D.sus_t2
  apply (sus_collapse D).null_of_pull ((change φ u.sus).base.sub (change φ u).sus.base)
  rw [pull_sub]
  have e := u.sus_pull.coeff φ
  rw [coeff_sub,coeff_pull,coeff_rise] at e
  exact e.chain (change φ u).sus_pull.flip

theorem change_smash [CompactSpace E.carrier] [T2Space E.carrier]
    (φ : R →+* S) (u : Red D R n) (v : Red E R m) :
    Null ((change φ (u.smash v)).co - ((change φ u).smash (change φ v)).co) := by
  letI := D.smash_t2 E
  apply (smash_collapse D E).null_of_pull
    ((change φ (u.smash v)).base.sub ((change φ u).smash (change φ v)).base)
  rw [pull_sub]
  have e := (u.smash_pull v).coeff φ
  rw [coeff_sub,coeff_pull,coeff_cross] at e
  exact e.chain ((change φ u).smash_pull (change φ v)).flip

end Red
end Barratt.AS

end

/-! The integral action of the fourth power map on the circle. -/
noncomputable section
namespace Barratt.AS
open CubeMap
attribute [local instance] circle_compact circle_t2

variable {X Y R : Type} [Ring R]

theorem d_nsmul (u : Co X R) (n : ℕ) : d (n • u) = n • d u := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,d_add,ih,succ_nsmul]

theorem pull_nsmul (f : X → Y) (v : Co Y R) (n : ℕ) :
    pull f (n • v) = n • pull f v := rfl

theorem gate_nsmul (S : Set X) (v : Co X R) (n : ℕ) :
    gate S (n • v) = n • gate S v := by
  funext l; simp [gate,smul_ite]

theorem Len.nsmul {m : ℕ} {u : Co X R} (h : Len m u) (n : ℕ) : Len m (n • u) :=
  fun l hl => by simp [h _ hl]

theorem Null.nsmul [TopologicalSpace X] {u : Co X R} (h : Null u) (n : ℕ) :
    Null (n • u) := fun x => (h x).nsmul n

theorem Germ.part [TopologicalSpace X] {x : X} {u : Co X R} (h : Germ x u) (n : ℕ) :
    Germ x (AS.part n u) := by
  obtain ⟨S,hS,hs⟩ := h
  exact ⟨S,hS,fun l hl => by simp [AS.part,hs l hl]⟩

theorem Exact.relative [TopologicalSpace X] {x : X} {u : Co X R} {n : ℕ}
    (h : Exact u) (hl : Len (n+1) u) (hb : Germ x u) :
    ∃ w, Len n w ∧ Germ x w ∧ Null (u - AS.d w) := by
  obtain ⟨v,hv,he⟩ := h.based_primitive hb
  refine ⟨part n v,part_len _ _,hv.part _,?_⟩
  have hh := he.part (n+1)
  rwa [part_sub,hl.part,← d_part] at hh

theorem circle_repeat : post fourCircle Chart.one = repeatDouble () 2 Chart.one := by
  apply GenLoop.ext
  intro t
  change fourCircle.f (Slot.circle (t ())) = _
  rw [Slot.repeatDouble_two,Chart.one_apply,Function.update_self,Slot.circle_four,four_apply]
  rfl

theorem circle_degree (i : Red S1 R 1) : Exact (pull fourCircle.f i.co - 4 • i.co) := by
  let e := Chart.homeo Chart.one Chart.one_good
  have he : reading i (cl (post fourCircle Chart.one)) = 4 • reading i (cl Chart.one) := by
    rw [circle_repeat,cl_repeat,reading_pow]
    rfl
  change QuotientAddGroup.mk' _ (onCube i (post fourCircle Chart.one)) =
    4 • QuotientAddGroup.mk' _ (onCube i Chart.one) at he
  rw [← map_nsmul] at he
  have hh : Exact (onCube i (post fourCircle Chart.one) - 4 • onCube i Chart.one) :=
    QuotientAddGroup.eq_iff_sub_mem.mp he
  have ht : ⇑(descend (post fourCircle Chart.one)).f = fourCircle.f ∘ e := by
    funext x; exact Quot.inductionOn x fun _ => rfl
  have hf : ⇑(descend Chart.one).f = e := rfl
  rw [onCube,onCube,ht,hf,← pull_pull,← pull_nsmul,← pull_sub] at hh
  have h := hh.pull e.symm.continuous
  rwa [pull_pull,show e ∘ e.symm = id from funext e.apply_symm_apply,pull_id] at h

theorem circle_primitive (i : Red S1 R 1) :
    ∃ w, Len 1 w ∧ Germ S1.pt w ∧ Null (pull fourCircle.f i.co - 4 • i.co - d w) :=
  (circle_degree i).relative ((i.dim.pull _).sub (i.dim.nsmul _))
    ((Red.pre fourCircle i).base.sub (i.base.nsmul _))

end Barratt.AS

end
