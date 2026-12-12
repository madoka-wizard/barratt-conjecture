import Barratt.AS.Pasting

/-! The two coordinate maps on an unreduced mapping cone. They are
continuous on the regions where they are used. -/
noncomputable section
namespace Barratt.AS.Cone
open Set Topology
open scoped unitInterval

abbrev Raw (L K : Based) := L.carrier ⊕ I × K.carrier

variable {L K : Based} (a : K.Map L)

inductive Rel : Raw L K → Raw L K → Prop
  | attach (z : K.carrier) : Rel (.inr (0,z)) (.inl (a.f z))
  | tip (z w : K.carrier) : Rel (.inr (1,z)) (.inr (1,w))

variable {a} {J : Raw L K → Raw L K → Prop}

structure Data (a : K.Map L) (J : Raw L K → Raw L K → Prop) : Prop where
  step : ∀ x y, J x y → Rel a x y

def lower (J : Raw L K → Raw L K → Prop) : C(L.carrier,Quot J) :=
  ⟨fun z => Quot.mk J (.inl z),continuous_quot_mk.comp continuous_inl⟩

def top (J : Raw L K → Raw L K → Prop) : C(I × K.carrier,Quot J) :=
  ⟨fun z => Quot.mk J (.inr z),continuous_quot_mk.comp continuous_inr⟩

variable (b : Data a J)

def height (b : Data a J) : C(Quot J,I) :=
  ⟨Quot.lift (Sum.elim (fun _ => 0) Prod.fst)
    (fun x y h => by cases b.step x y h <;> rfl),
    continuous_quot_lift _ (continuous_const.sumElim continuous_fst)⟩

def retract (b : Data a J) : Quot J → L.carrier :=
  Quot.lift (Sum.elim id (fun z => if z.1 = 1 then L.pt else a.f z.2))
    (fun x y h => by cases b.step x y h <;> simp)

def angular (b : Data a J) : Quot J → K.carrier :=
  Quot.lift (Sum.elim (fun _ => K.pt) (fun z => if z.1 = 0 ∨ z.1 = 1 then K.pt else z.2))
    (fun x y h => by cases b.step x y h <;> simp)

@[simp] theorem height_lower (x : L.carrier) : height b (lower J x) = 0 := rfl
@[simp] theorem height_top (t : I) (z : K.carrier) : height b (top J (t,z)) = t := rfl
@[simp] theorem retract_lower (x : L.carrier) : retract b (lower J x) = x := rfl

theorem retract_top {t : I} (ht : t ≠ 1) (z : K.carrier) :
    retract b (top J (t,z)) = a.f z := if_neg ht

theorem angular_top {t : I} (ht : t ≠ 0) (ht' : t ≠ 1) (z : K.carrier) :
    angular b (top J (t,z)) = z := if_neg (not_or.mpr ⟨ht,ht'⟩)

theorem retract_cont {x : Quot J} (h : height b x ≠ 1) : ContinuousAt (retract b) x := by
  let V := {z | height b z ≠ 1}
  have vo : IsOpen V := isOpen_ne_fun (height b).continuous continuous_const
  have hc : ContinuousOn (retract b) V := by
    rw [isQuotientMap_quot_mk.continuousOn_isOpen_iff vo]
    let r : C(Raw L K,L.carrier) := ⟨Sum.elim id (fun z => a.f z.2),
      continuous_id.sumElim (a.f.continuous.comp continuous_snd)⟩
    refine r.continuous.continuousOn.congr ?_
    rintro (z|⟨t,z⟩) hz
    · rfl
    · exact retract_top b (t := t) hz z
  exact hc.continuousAt (vo.mem_nhds h)

theorem angular_cont {x : Quot J} (h : height b x ≠ 0) (h' : height b x ≠ 1) :
    ContinuousAt (angular b) x := by
  let V := {z | height b z ≠ 0} ∩ {z | height b z ≠ 1}
  have vo : IsOpen V := (isOpen_ne_fun (height b).continuous continuous_const).inter
    (isOpen_ne_fun (height b).continuous continuous_const)
  have hc : ContinuousOn (angular b) V := by
    rw [isQuotientMap_quot_mk.continuousOn_isOpen_iff vo]
    let r : C(Raw L K,K.carrier) := ⟨Sum.elim (fun _ => K.pt) Prod.snd,
      continuous_const.sumElim continuous_snd⟩
    refine r.continuous.continuousOn.congr ?_
    rintro (z|⟨t,z⟩) hz
    · exact (hz.1 rfl).elim
    · exact angular_top b (t := t) hz.1 hz.2 z
  exact hc.continuousAt (vo.mem_nhds ⟨h,h'⟩)

theorem agreement (x : Quot J) (h : height b x ≠ 0) (h' : height b x ≠ 1) :
    retract b x = a.f (angular b x) := by
  revert h h'
  refine Quot.inductionOn x ?_
  rintro (z|⟨t,z⟩) ht ht'
  · exact (ht rfl).elim
  · change retract b (top J (t,z)) = a.f (angular b (top J (t,z)))
    rw [retract_top b (t := t) ht' z,angular_top b (t := t) ht ht' z]

end Barratt.AS.Cone
