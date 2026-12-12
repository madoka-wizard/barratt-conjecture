import Barratt.AS.Cone.Basic
import Barratt.AS.Vanish
import Barratt.AS.Chart
import Barratt.Projective.UpperSection

/-! Extension of a cocycle over a mapping cone. The only required input
is a primitive along the attaching map. The construction also controls
the whole line above the basepoint in the reduced case. -/
noncomputable section
namespace Barratt.AS.Cone
open Filter Set Topology
open scoped unitInterval

variable {L K : Based} {a : K.Map L} {J : Raw L K → Raw L K → Prop}
  (b : Data a J) {R : Type} [Ring R] {n : ℕ}

def main (b : Data a J) := {x | (height b x : ℝ) < 2/3}
def band (b : Data a J) := {x | 1/3 < (height b x : ℝ)}

theorem height_cont : Continuous (fun x => (height b x : ℝ)) := by fun_prop

theorem main_open : IsOpen (main b) := isOpen_lt (height_cont b) continuous_const
theorem band_open : IsOpen (band b) := isOpen_lt continuous_const (height_cont b)

variable (u : Red L R n) (w : Co K.carrier R)

def adjusted : Co (Quot J) R :=
  pull (retract b) u.co - d (gate (band b) (pull (angular b) w))

def extend : Co (Quot J) R := gate (main b) (adjusted b u w)

theorem extend_len (hw : Len n w) : Len (n+1) (extend b u w) :=
  gate_len ((u.dim.pull _).sub (gate_len (hw.pull _) _).d) _

theorem near_middle (e : Null (pull a.f u.co - d w)) {x : Quot J}
    (h : x ∈ band b) (h' : height b x ≠ 1) : Germ x (adjusted b u w) := by
  have hn : height b x ≠ 0 := by
    intro he
    change 1/3 < (height b x : ℝ) at h
    rw [he] at h; norm_num at h
  have h₀ : (retract b) =ᶠ[𝓝 x] a.f ∘ angular b := by
    filter_upwards [(isOpen_ne_fun (height b).continuous (continuous_const (y := (0:I)))).mem_nhds hn,
      (isOpen_ne_fun (height b).continuous (continuous_const (y := (1:I)))).mem_nhds h']
      with z h₁ h₂
    exact agreement b z h₁ h₂
  have ha := Germ.pull (f := angular b) (e _) (angular_cont b hn h')
  rw [pull_sub,pull_pull,← d_pull] at ha
  have h₁ : Germ x (pull (retract b) u.co - pull (a.f ∘ angular b) u.co) := by
    refine ⟨{z | retract b z = a.f (angular b z)},h₀,?_⟩
    intro l hl
    have eq : l.map (retract b) = l.map (a.f ∘ angular b) := List.map_congr_left hl
    rw [Pi.sub_apply,pull_apply,pull_apply,eq,sub_self]
  have h₂ := (gate_inside ((band_open b).mem_nhds h) (pull (angular b) w)).d
  rw [d_sub] at h₂
  have ht := (h₁.add ha).sub h₂
  rw [sub_add_sub_cancel,sub_sub_sub_cancel_right] at ht
  exact ht

theorem near_tip (x : Quot J) (h : height b x = 1) : Germ x (extend b u w) := by
  refine gate_outside ?_ ?_
  · have hh : 2/3 < (height b x : ℝ) := by rw [h]; norm_num
    apply mem_of_superset ((isOpen_lt continuous_const (height_cont b)).mem_nhds hh)
    exact fun y hy => not_lt_of_ge (le_of_lt (show 2/3 < (height b y : ℝ) from hy))
  · change u.co [] - 0 = 0
    rw [u.base.nil,sub_zero]

theorem extend_closed (e : Null (pull a.f u.co - d w)) : Closed (extend b u w) := by
  intro x
  by_cases ht : height b x = 1
  · exact (near_tip b u w x ht).d
  by_cases hm : x ∈ main b
  · have hc := (gate_inside ((main_open b).mem_nhds hm) (adjusted b u w)).d
    rw [d_sub] at hc
    have he : Germ x (d (adjusted b u w)) := by
      unfold adjusted
      rw [d_sub,d_d,sub_zero,d_pull]
      exact Germ.pull (u.closed _) (retract_cont b ht)
    have h := hc.add he
    rw [sub_add_cancel] at h
    exact h
  · have hb : x ∈ band b := by
      change ¬ (height b x : ℝ) < 2/3 at hm
      change 1/3 < (height b x : ℝ)
      linarith
    exact ((near_middle b u w e hb ht).gate _).d

theorem extend_lower (hw : w [] = 0) : pull (lower J) (extend b u w) = u.co := by
  have hz : pull (lower J) (gate (band b) (pull (angular b) w)) = 0 := by
    rw [gate_pull,pull_pull]
    funext l
    cases l with
    | nil => exact (gate_nil _ _).trans hw
    | cons x l =>
      rw [gate,if_neg]
      · rfl
      · intro h
        have e := h x List.mem_cons_self
        change 1/3 < (height b (lower J x) : ℝ) at e
        norm_num at e
  have he : pull (lower J) (adjusted b u w) = u.co := by
    rw [adjusted,pull_sub,← d_pull,hz,d_zero,sub_zero,pull_pull,
      show retract b ∘ lower J = id from rfl,pull_id]
  rw [extend,gate_pull,he]
  funext l
  have h : ∀ z ∈ l, z ∈ lower J ⁻¹' main b := by
    intro z _
    change (height b (lower J z) : ℝ) < 2/3
    norm_num
  rw [gate,if_pos h]

theorem near_lower (hw : w [] = 0) {x : Quot J} (h : height b x = 0)
    (hx : retract b x = L.pt) : Germ x (extend b u w) := by
  have hf : Germ x (pull (retract b) u.co) :=
    Germ.pull (f := retract b) (hx.symm ▸ u.base) (retract_cont b (by rw [h]; exact zero_ne_one))
  have hg : (band b)ᶜ ∈ 𝓝 x := by
    have he : (height b x : ℝ) < 1/3 := by rw [h]; norm_num
    apply mem_of_superset ((isOpen_lt (height_cont b) continuous_const).mem_nhds he)
    exact fun y hy => not_lt_of_ge (le_of_lt (show (height b y : ℝ) < 1/3 from hy))
  exact (hf.sub (gate_outside hg (u := pull (angular b) w) hw).d).gate _

theorem extend_base (hw : w [] = 0) : Germ (lower J L.pt) (extend b u w) :=
  near_lower b u w hw rfl rfl

theorem extend_line (hw : Germ K.pt w) (t : I) : Germ (top J (t,K.pt)) (extend b u w) := by
  by_cases ht : t = 1
  · exact near_tip b u w _ ht
  have h : retract b (top J (t,K.pt)) = L.pt := (retract_top b ht _).trans a.base
  by_cases hz : t = 0
  · exact near_lower b u w hw.nil hz h
  have hf : Germ (top J (t,K.pt)) (pull (retract b) u.co) :=
    Germ.pull (f := retract b) (h.symm ▸ u.base) (retract_cont b ht)
  have hg : Germ (top J (t,K.pt)) (pull (angular b) w) :=
    Germ.pull (f := angular b) (by rw [angular_top b hz ht]; exact hw) (angular_cont b hz ht)
  exact (hf.sub (hg.gate _).d).gate _

end Barratt.AS.Cone

end

/-! The four-dimensional class of the quaternionic projective plane.
Its restriction to the projective line is the suspension generator,
since the four-dimensional cocycle on the attaching sphere is exact. -/
noncomputable section
namespace Barratt.AS
open HopfCone

theorem four_compact : CompactSpace CellMap.S4.carrier := inferInstanceAs (CompactSpace S4)
theorem four_t2 : T2Space CellMap.S4.carrier := inferInstanceAs (T2Space S4)
theorem seven_compact : CompactSpace CellMap.S7.carrier :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
theorem seven_t2 : T2Space CellMap.S7.carrier := inferInstanceAs (T2Space S7)
theorem circle_compact : CompactSpace S1.carrier := inferInstanceAs (CompactSpace Circle)
theorem circle_t2 : T2Space S1.carrier := inferInstanceAs (T2Space Circle)

attribute [local instance] four_compact four_t2 seven_compact seven_t2 circle_compact circle_t2
  HP2_compact HP2_t2 based_nonempty

variable (R : Type) [Ring R]

theorem seven_vanish : Vanishes CellMap.S7.carrier R 4 := by
  letI := S1.susp_t2 6
  let e : Fin 7 ≃ Fin 6 ⊕ Unit := Fintype.equivOfCardEq (by simp)
  have h : Chart.Good (D := CellMap.S7) Chart.seven := Chart.seven_good
  exact (susp_vanish (R := R) (n := 4) Collar.circle 6 (by decide)).homeo
    (charts e h (Chart.susp_good 6 _ Chart.one_good))

def attaching : CellMap.S7.Map CellMap.S4 := ⟨hopf,hopf_base⟩

def hopfData : Cone.Data attaching HopfCell.Rel where
  step _ _ h := by
    cases h with
    | attach q => exact Cone.Rel.attach (a := attaching) q
    | tip q r => exact Cone.Rel.tip (a := attaching) q r

variable [Nontrivial R]

theorem at_circle : ∃ u : Red S1 R 1, Strong u.co :=
  sphere_class R (n := 0) (by simp) Chart.one_good

theorem at_seven : ∃ u : Red CellMap.S7 R 7, Strong u.co :=
  sphere_class R (D := CellMap.S7) (n := 6) (by simp) Chart.seven_good

theorem at_four : ∃ u : Red CellMap.S4 R 4, Strong u.co :=
  sphere_class R (D := CellMap.S4) (n := 3) (by simp) Chart.four_good

theorem projective_class :
    ∃ v : Red HP2 R 4, Strong (pull CellMap.low.f v.co) := by
  obtain ⟨u,hu⟩ := at_four R
  have he := seven_vanish R _ (u.dim.pull attaching.f) (u.closed.pull attaching.f.continuous)
  obtain ⟨w,hw,hc⟩ := he.primitive (u.dim.pull attaching.f)
  have hz : w [] = 0 := hw [] (by decide)
  let c := Cone.extend hopfData u w
  have hb : Germ (HopfCell.homeo.symm HP2.pt) c := by
    have e : HopfCell.homeo.symm HP2.pt = Cone.lower (L := CellMap.S4) (K := CellMap.S7) HopfCell.Rel CellMap.S4.pt :=
      HopfCell.homeo.symm_apply_apply (Cone.lower (L := CellMap.S4) (K := CellMap.S7) HopfCell.Rel CellMap.S4.pt)
    rw [e]
    exact Cone.extend_base _ _ _ hz
  let v : Red HP2 R 4 :=
    ⟨pull HopfCell.homeo.symm c,(Cone.extend_len hopfData u w hw).pull _,
      (Cone.extend_closed hopfData u w hc).pull HopfCell.homeo.symm.continuous,
      hb.pull HopfCell.homeo.symm.continuous.continuousAt⟩
  refine ⟨v,?_⟩
  have e : HopfCell.homeo.symm ∘ CellMap.low.f = Cone.lower (L := CellMap.S4) (K := CellMap.S7) HopfCell.Rel :=
    funext fun x => HopfCell.homeo.symm_apply_apply (Cone.lower (L := CellMap.S4) (K := CellMap.S7) HopfCell.Rel x)
  change Strong (pull CellMap.low.f (pull HopfCell.homeo.symm (Cone.extend hopfData u w)))
  rw [pull_pull,e,Cone.extend_lower _ _ _ hz]
  exact hu

end Barratt.AS

end

/-! The characteristic map onto the upper quotient detects a
degree-eight generator. A return along the fixed meridian closes the
path on the unreduced suspension, giving a trace before the reduction. -/
noncomputable section
namespace Barratt.AS
open UpperSlot UpperSphere HopfCone LoopFam unitInterval
open scoped unitInterval

attribute [local instance] seven_compact seven_t2 four_compact HP2_compact HP2_t2 based_nonempty

theorem upper_compact : CompactSpace U.carrier :=
  Quot.compactSpace (r := fun x y => x ∈ Set.range lower ∧ y ∈ Set.range lower)
theorem upper_t2 : T2Space U.carrier := by
  letI : CompactSpace S4 := four_compact
  exact collapse_t2 (Set.range lower) (isCompact_range lower.continuous).isClosed

def returnArc : C(I × S7,UpperSphere.Space) :=
  ⟨fun z => if (z.1:ℝ) ≤ 1/2 then Quot.mk UpperSphere.Rel (early z.1,z.2)
            else Quot.mk UpperSphere.Rel (σ (late z.1),base7),by
    refine continuous_if_le (by fun_prop) continuous_const
      (Continuous.continuousOn (continuous_quot_mk.comp (by fun_prop)))
      (Continuous.continuousOn (continuous_quot_mk.comp (by fun_prop))) ?_
    intro z hz
    rw [early_full hz.ge,late_empty hz.le,symm_zero]
    exact Quot.sound (.tip _ _)⟩

theorem arc_zero (z : S7) : returnArc (0,z) = south := by
  simp only [returnArc,ContinuousMap.coe_mk]
  rw [if_pos (by norm_num),early_zero]
  exact Quot.sound (.bottom _ _)
theorem arc_one (z : S7) : returnArc (1,z) = south := by
  simp only [returnArc,ContinuousMap.coe_mk]
  rw [if_neg (by norm_num),late_one,symm_one]
  rfl

def earlyProd : C(I × S7,I × S7) := ⟨fun z => (early z.1,z.2),by fun_prop⟩

theorem reduced_arc : reduce ∘ returnArc = CellMap.S7.meridian ∘ earlyProd := by
  funext z
  simp only [Function.comp_apply,returnArc,earlyProd,ContinuousMap.coe_mk]
  split
  · rfl
  · rw [early_full (le_of_not_ge ‹_›),reduce_apply]
    exact (CellMap.S7.meridian_base _ _ (.inr (.inr rfl))).trans
      (CellMap.S7.meridian_base _ _ (.inr (.inl rfl))).symm

variable {R : Type} [Ring R]

def upper_trace (u : Red CellMap.S7 R 7) :
    Trace returnArc u.co (pull reduce u.sus.co) where
  ends z := (arc_one z).trans (arc_zero z).symm
  primitive := pull earlyProd (ramp u.co)
  based := (ramp_nil _).trans u.base.nil
  cob := by
    rw [pull_pull,reduced_arc,← pull_pull,d_pull]
    exact u.sus_pull.pull earlyProd.continuous
  edge := by
    have a : earlyProd ∘ Prod.mk 0 = Prod.mk 0 := funext fun _ => Prod.ext early_zero rfl
    have b : earlyProd ∘ Prod.mk 1 = Prod.mk 1 := funext fun _ => Prod.ext early_one rfl
    rw [endDiff,pull_pull,pull_pull,a,b,ramp_zero u.base.nil,ramp_one,sub_zero]

theorem upper_class (R : Type) [Ring R] [Nontrivial R] :
    ∃ v : Red U R 8, Strong (pull CellMap.high.f v.co) := by
  letI : CompactSpace S7 := seven_compact
  letI : CompactSpace UpperSphere.Space := Quot.compactSpace
  obtain ⟨u,hu⟩ := at_seven R
  let v := Red.pre sectionMap u.sus
  have he : sectionMap.f ∘ homeo = reduce :=
    funext fun x => congrArg reduce (homeo.symm_apply_apply x)
  have hc : Strong (pull homeo v.co) := by
    change Strong (pull homeo (pull sectionMap.f u.sus.co))
    rw [pull_pull,he]
    exact hu.of_trace (upper_trace u) (u.sus.closed.pull reduce.continuous)
  have hd := Strong.of_homotopy v.closed hc high_homotopic.homotopic.symm
  change Strong (pull (CellMap.high.f ∘ reduce) v.co) at hd
  rw [← pull_pull] at hd
  exact ⟨v,hd.of_pull reduce.continuous (v.closed.pull CellMap.high.f.continuous)⟩

end Barratt.AS

end
