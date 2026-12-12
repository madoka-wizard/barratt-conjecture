import Barratt.Topology.SusChart
import Barratt.Samelson.Bracket
import Barratt.Loops.Family

/-!
# Pinching the first input in the mixed fourfold smash

The map `proj` has the strict universal property of the quotient by the
image of `Phi.attach`. On the Moore model the pinch only identifies points
of the bottom circle. The same description of nontrivial fibers persists
under suspension and smashing, and compactness supplies the quotient
topology. No homotopy extension property is needed here.
-/

noncomputable section
namespace Barratt.Cofiber
open scoped unitInterval
open Topology

abbrev Top := (TopA.smash Slot.A).smash Block.B

def proj : Phi.Mixed.Map Top :=
  Based.smashRight (Based.smashRight q Slot.A) Block.B

theorem q_kill (x : Slot.A.carrier) : q.f (Slot.inc.f x) = TopA.pt :=
  Based.suspMap_composite_base (Based.smashRight bottom HP2)
    (Based.smashRight pinchMoore HP2)
    (Based.smashRight_composite_base bottom pinchMoore pinchMoore_bottom HP2) 18 x

theorem kill (x : Phi.Four.carrier) : proj.f (Phi.attach.f x) = Top.pt :=
  Based.smashRight_composite_base Block.j (Based.smashRight q Slot.A)
    (Based.smashRight_composite_base Slot.inc q q_kill Slot.A) Block.B x

theorem q_fiber (x : Y.carrier) (h : q.f x = TopA.pt) : ∃ a, Slot.inc.f a = x :=
  Based.suspMap_fiber (Based.smashRight bottom HP2)
    (Based.smashRight pinchMoore HP2)
    (Based.smashRight_fiber bottom pinchMoore pinchMoore_fiber HP2) 18 x h

theorem proj_fiber (x : Phi.Mixed.carrier) :
    proj.f x = Top.pt ↔ ∃ z, Phi.attach.f z = x := by
  constructor
  · exact Based.smashRight_fiber Block.j (Based.smashRight q Slot.A)
      (Based.smashRight_fiber Slot.inc q q_fiber Slot.A) Block.B x
  · rintro ⟨z,rfl⟩
    exact kill z

theorem q_surjective : Function.Surjective q.f :=
  Based.suspMap_surjective (Based.smashRight pinchMoore HP2)
    (Based.smashRight_surjective pinchMoore pinchMoore_surjective HP2) 18

theorem proj_surjective : Function.Surjective proj.f :=
  Based.smashRight_surjective (Based.smashRight q Slot.A)
    (Based.smashRight_surjective q q_surjective Slot.A) Block.B

private theorem collapse_inj {E : Type} (P : E → Prop) (x y : E)
    (h : Quot.mk (fun a b => P a ∧ P b) x = Quot.mk _ y) (hx : ¬P x) : x = y := by
  let mark : Quot (fun a b => P a ∧ P b) → Prop :=
    Quot.lift (fun t => x = t) (by
      intro a b hab
      apply propext
      constructor
      · rintro rfl
        exact (hx hab.1).elim
      · rintro rfl
        exact (hx hab.2).elim)
  exact (congrArg mark h).mp rfl

private def Single {E F : Based} (v : E.Map F) : Prop :=
  ∀ x y, v.f x = v.f y → v.f x ≠ F.pt → x = y

private theorem single_pinch : Single pinchMoore := by
  intro x y
  refine Quot.inductionOn x (fun a => ?_)
  refine Quot.inductionOn y (fun b => ?_)
  rcases a with z | ⟨s,u⟩
  · intro _ h
    exact (h rfl).elim
  rcases b with z | ⟨t,v⟩
  · intro h hn
    exact (hn h).elim
  intro h hn
  have he := collapse_inj (fun p : I × S1.carrier => p.1 = 0 ∨ p.1 = 1 ∨ p.2 = S1.pt)
    (s,u) (t,v) h (fun hp => hn (S1.meridian_base _ _ hp))
  exact congrArg (fun p => Quot.mk ConeRel (.inr p)) he

private theorem single_smash {E F : Based} (v : E.Map F) (hv : Single v) (B : Based) :
    Single (Based.smashRight v B) := by
  intro x y
  refine Quot.inductionOn x (fun p => ?_)
  refine Quot.inductionOn y (fun q' => ?_)
  rcases p with ⟨a,b⟩
  rcases q' with ⟨c,d⟩
  intro he hn
  have hp := collapse_inj (fun p : F.carrier × B.carrier => p.1 = F.pt ∨ p.2 = B.pt)
    (v.f a,b) (v.f c,d) he (fun h => hn ((F.smash_eq_base_iff B _ _).mpr h))
  have ha := hv a c (congrArg Prod.fst hp)
    (fun h => hn ((F.smash_eq_base_iff B _ _).mpr (.inl h)))
  have hb := congrArg Prod.snd hp
  exact congrArg (Quot.mk _) (Prod.ext ha hb)

private theorem single_susp {E F : Based} (v : E.Map F) (hv : Single v) (n : Nat) :
    Single (Based.suspMap v n) := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    intro x y
    refine Quot.inductionOn x (fun p => ?_)
    refine Quot.inductionOn y (fun q' => ?_)
    rcases p with ⟨s,a⟩
    rcases q' with ⟨t,b⟩
    intro he hn
    let w := Based.suspMap v n
    have hp := collapse_inj
      (fun p : I × (F.susp n).carrier => p.1 = 0 ∨ p.1 = 1 ∨ p.2 = (F.susp n).pt)
      (s,w.f a) (t,w.f b) he (fun h => hn ((F.susp n).meridian_base _ _ h))
    have ha := ih a b (congrArg Prod.snd hp)
      (fun h => hn ((F.susp n).meridian_base _ _ (.inr (.inr h))))
    have hs := congrArg Prod.fst hp
    exact congrArg (Quot.mk _) (Prod.ext hs ha)

theorem proj_injective_off_base (x y : Phi.Mixed.carrier)
    (h : proj.f x = proj.f y) (hn : proj.f x ≠ Top.pt) : x = y :=
  single_smash (Based.smashRight q Slot.A)
    (single_smash q (single_susp (Based.smashRight pinchMoore HP2)
      (single_smash pinchMoore single_pinch HP2) 18) Slot.A) Block.B x y h hn

theorem topA_compact : CompactSpace TopA.carrier := by
  letI : CompactSpace S1.carrier := inferInstanceAs (CompactSpace Circle)
  letI := HP2_compact
  letI := S1.sus_compact
  letI := S1.sus.smash_compact HP2
  exact (S1.sus.smash HP2).susp_compact 18

theorem topA_t2 : T2Space TopA.carrier := by
  letI : CompactSpace S1.carrier := inferInstanceAs (CompactSpace Circle)
  letI : T2Space S1.carrier := inferInstanceAs (T2Space Circle)
  letI := HP2_compact
  letI := HP2_t2
  letI := S1.sus_compact
  letI := S1.sus_t2
  letI := S1.sus.smash_compact HP2
  letI := S1.sus.smash_t2 HP2
  exact (S1.sus.smash HP2).susp_t2 18

theorem proj_quotient : IsQuotientMap proj.f := by
  letI := Samelson.A_compact
  letI := Samelson.A_t2
  letI := Y_compact
  letI := topA_compact
  letI := topA_t2
  letI := Slot.A.smash_compact Slot.A
  letI := Y.smash_compact Slot.A
  letI := Block.C₁.smash_compact Block.B
  letI : T2Space Top.carrier := Balanced.four_t2
  exact IsQuotientMap.of_surjective_continuous proj_surjective proj.f.continuous

variable {D : Based} (m : Phi.Mixed.Map D) (hm : ∀ x, m.f (Phi.attach.f x) = D.pt)

include hm in
theorem constant_on_fibers (x y : Phi.Mixed.carrier) (h : proj.f x = proj.f y) :
    m.f x = m.f y := by
  by_cases hn : proj.f x = Top.pt
  · obtain ⟨a,ha⟩ := (proj_fiber x).mp hn
    obtain ⟨b,hb⟩ := (proj_fiber y).mp (h.symm.trans hn)
    rw [← ha, ← hb, hm a, hm b]
  · exact congrArg m.f (proj_injective_off_base x y h hn)

private def pick (x : Top.carrier) := (proj_surjective x).choose

private theorem pick_spec (x : Top.carrier) : proj.f (pick x) = x :=
  (proj_surjective x).choose_spec

def factor : Top.Map D where
  f := ⟨fun x => m.f (pick x), by
    apply proj_quotient.continuous_iff.mpr
    exact m.f.continuous.congr (fun x => constant_on_fibers m hm x _ (pick_spec _).symm)⟩
  base := by
    exact (constant_on_fibers m hm (pick Top.pt) Phi.Mixed.pt
      ((pick_spec _).trans proj.base.symm)).trans m.base

theorem factor_proj (x : Phi.Mixed.carrier) :
    (factor m hm).f (proj.f x) = m.f x :=
  constant_on_fibers m hm _ x (pick_spec _)

theorem factor_unique (v : Top.Map D) (hv : ∀ x, v.f (proj.f x) = m.f x) :
    v.f = (factor m hm).f := by
  apply ContinuousMap.ext
  intro y
  obtain ⟨x,rfl⟩ := proj_surjective y
  exact (hv x).trans (factor_proj m hm x).symm

end Barratt.Cofiber
