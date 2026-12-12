import Barratt.AS.Sq.Row
import Barratt.Projective.Meet

/-! Only the two positive cell degrees can occur on HP². -/
noncomputable section
namespace Barratt.AS

attribute [local instance] four_compact four_t2 seven_compact seven_t2
  Based.sus_compact Based.sus_t2 Based.susp_t2

variable {R : Type} [Ring R] {n : ℕ}

theorem four_above (e : 4 < n) : Vanishes CellMap.S4.carrier R n :=
  sphere_above (D := CellMap.S4) (k := 3) (by simp) Chart.four_good e

theorem seven_outside (e : n ≠ 7) : Vanishes CellMap.S7.carrier R n := by
  rcases lt_or_gt_of_ne e with lt|gt
  · let p : Fin 7 ≃ Fin 6 ⊕ Unit := Fintype.equivOfCardEq (by simp)
    have h : Chart.Good (D := CellMap.S7) Chart.seven := Chart.seven_good
    have d : Vanishes (two.sus.susp 6).carrier R n := by
      letI := two_compact
      letI := two_t2
      have hh : (two.sus.susp 6) = two.susp 7 := rfl
      rw [hh]
      exact susp_vanish two_collar 7 lt
    letI := two_compact
    letI := two_t2
    exact d.homeo (charts p h (Chart.susp_good 6 _ loop2_good))
  · exact sphere_above (D := CellMap.S7) (k := 6) (by simp) Chart.seven_good gt

theorem plane_vanish (hn : 4 < n) (he : n ≠ 8) : Vanishes HP2.carrier R n := by
  obtain ⟨i,rfl⟩ : ∃ i, n = i+2 := ⟨n-2,by omega⟩
  exact (Cone.vanish attaching (four_above (R := R) hn)
    (seven_outside (by omega))).homeo hopf_equiv.symm

theorem plane_lower_squares (u : Red HP2 F₂ 4) : TrivialBelow u 4 := by
  intro i hi he
  exact zero_value.mpr (plane_vanish (n := 4+i) (by omega) (by omega) _
    (u.square i).dim (u.square i).closed)

theorem plane_upper_squares (u : Red HP2 F₂ 8) : TrivialBelow u 5 := by
  intro i hi _
  exact zero_value.mpr (plane_vanish (n := 8+i) (by omega) (by omega) _
    (u.square i).dim (u.square i).closed)

end Barratt.AS

end

/-! Intersecting two representatives of the degree-four class.
Their product is the top smash class, pulled back by the quotient. -/
noncomputable section
namespace Barratt.AS
open Plane Filter Set Topology
open scoped OnePoint Quaternion

attribute [local instance] four_compact four_t2 HP2_compact HP2_t2 based_nonempty

theorem affine_open : IsOpenMap affine := by
  intro S hS
  have he := chart_image (OnePoint.some '' S) (by
    rintro ⟨x,_,h⟩; exact OnePoint.coe_ne_infty x h)
  rw [Set.preimage_image_eq _ OnePoint.coe_injective] at he
  rw [← he]
  exact (OnePoint.isOpenMap_coe _ hS).preimage continuous_chart

variable {R : Type} [Ring R]

theorem affine_germ {u : Co HP2.carrier R} {z : ℍ × ℍ} (h : Germ z (pull affine u)) :
    Germ (affine z) u := by
  obtain ⟨S,hS,hs⟩ := h
  refine ⟨affine '' S,affine_open.image_mem_nhds hS,?_⟩
  let f : HP2.carrier → ℍ × ℍ := fun x => Option.getD (chart x) 0
  have hf (a : ℍ × ℍ) : f (affine a) = a := by unfold f; rw [chart_affine]; rfl
  intro l hl
  have he : (l.map f).map affine = l := by
    rw [List.map_map]
    apply Eq.trans _ (List.map_id l)
    apply List.map_congr_left
    intro x hx
    obtain ⟨y,_,rfl⟩ := hl _ hx
    rw [Function.comp_apply,hf,id_eq]
  rw [← he]
  apply hs
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  obtain ⟨z,hz,rfl⟩ := hl x hx
  rwa [hf]

def sliceClass (u : Red HP2 R 4) := Red.pre slice u

def chartClass (u : Red HP2 R 4) : Red Plane.W R 8 :=
  (sliceClass u).smash (sliceClass u)

def upperProduct (u : Red HP2 R 4) : Red UpperSlot.U R 8 :=
  Red.pre Plane.upper (chartClass u)

def paired (u : Red HP2 R 4) :=
  cup (pull Plane.first u.co) (pull Plane.second u.co)

def coords : C(ℍ × ℍ, CellMap.S4.carrier × CellMap.S4.carrier) :=
  ⟨Prod.map OnePoint.some OnePoint.some,OnePoint.continuous_coe.prodMap OnePoint.continuous_coe⟩

theorem affine_product (u : Red HP2 R 4) :
    Null (pull affine (pull productMap.f (chartClass u).co) -
      cup (pull (fun z : ℍ × ℍ => slice.f ↑z.1) u.co)
        (pull (fun z : ℍ × ℍ => slice.f ↑z.2) u.co)) := by
  have h := ((sliceClass u).smash_pull (sliceClass u)).pull coords.continuous
  rw [pull_sub,pull_pull,cross,pull_cup,pull_pull,pull_pull] at h
  rw [pull_pull,show productMap.f ∘ affine = CellMap.S4.pair CellMap.S4 ∘ coords from
    funext fun _ => product_affine _ _]
  simp only [sliceClass,Red.pre,pull_pull] at h
  exact h

theorem paired_affine (u : Red HP2 R 4) :
    Null (pull affine (paired u) -
      cup (pull (fun z : ℍ × ℍ => slice.f ↑z.1) u.co)
        (pull (fun z : ℍ × ℍ => slice.f ↑z.2) u.co)) := by
  rw [paired,pull_cup,pull_pull,pull_pull]
  rintro ⟨a,b⟩
  by_cases h : ‖a‖ < 2 ∧ ‖b‖ < 2
  · have e : ∀ᶠ z : ℍ × ℍ in 𝓝 (a,b), ‖z.1‖ < 2 ∧ ‖z.2‖ < 2 :=
      ((isOpen_lt continuous_fst.norm continuous_const).inter
        (isOpen_lt continuous_snd.norm continuous_const)).mem_nhds h
    refine ⟨_,e,?_⟩
    intro l hl
    rw [Pi.sub_apply,sub_eq_zero]
    apply cup_congr
    · intro s hs
      exact congrArg u.co (List.map_congr_left fun z hz =>
        small_first _ _ (by have he := (hl z (hs z hz)).2; linarith [norm_nonneg z.1]))
    · intro s hs
      exact congrArg u.co (List.map_congr_left fun z hz =>
        small_second _ _ (by have he := (hl z (hs z hz)).1; linarith [norm_nonneg z.2]))
  rcases le_total ‖b‖ ‖a‖ with le|le
  · have ha : 2 ≤ ‖a‖ := by grind
    have e : Germ (a,b) (pull (Plane.first ∘ affine) u.co) :=
      Germ.pull (by rw [Function.comp_apply,far_first _ _ ha le]; exact u.base)
        (Plane.first.continuous.comp affine.continuous).continuousAt
    have f : Germ (a,b) (pull (fun z : ℍ × ℍ => slice.f ↑z.1) u.co) :=
      Germ.pull (by rw [slice_far _ ha]; exact u.base)
        (slice.f.continuous.comp (OnePoint.continuous_coe.comp continuous_fst)).continuousAt
    exact (e.cup_left _).sub (f.cup_left _)
  · have hb : 2 ≤ ‖b‖ := by grind
    have e : Germ (a,b) (pull (Plane.second ∘ affine) u.co) :=
      Germ.pull (by rw [Function.comp_apply,far_second _ _ hb le]; exact u.base)
        (Plane.second.continuous.comp affine.continuous).continuousAt
    have f : Germ (a,b) (pull (fun z : ℍ × ℍ => slice.f ↑z.2) u.co) :=
      Germ.pull (by rw [slice_far _ hb]; exact u.base)
        (slice.f.continuous.comp (OnePoint.continuous_coe.comp continuous_snd)).continuousAt
    exact (e.cup_right _).sub (f.cup_right _)

end Barratt.AS

end

/-! The cup square of a degree-four class on the quaternionic plane
is the pullback of a product on the top cell. The identity works
integrally as well as over the two coefficient rings in the test. -/
noncomputable section
namespace Barratt.AS
open Plane UpperSlot
open scoped unitInterval

attribute [local instance] four_compact four_t2 seven_compact seven_t2
  HP2_compact HP2_t2 based_nonempty

variable {R : Type} [Ring R]

theorem intersection_formula (u : Red HP2 R 4) :
    Null (pull productMap.f (chartClass u).co - paired u) := by
  intro x
  rcases chart_cases x with ⟨z,rfl⟩|⟨z,rfl⟩
  · have h : Germ (HopfCone.lower z) (pull productMap.f (chartClass u).co) :=
      Germ.pull (by rw [product_lower]; exact (chartClass u).base)
        productMap.f.continuous.continuousAt
    apply h.sub
    rcases lower_zero z with e|e
    · exact (Germ.pull (f := Plane.first) (by rw [e]; exact u.base)
        Plane.first.continuous.continuousAt).cup_left _
    · exact (Germ.pull (f := Plane.second) (by rw [e]; exact u.base)
        Plane.second.continuous.continuousAt).cup_right _
  · apply affine_germ
    rw [pull_sub]
    exact ((affine_product u).chain (paired_affine u).flip) z

def diag : C(HP2.carrier, HP2.carrier × HP2.carrier) := ⟨fun x => (x,x),by fun_prop⟩

def twoProjections : C(HP2.carrier, HP2.carrier × HP2.carrier) :=
  ⟨fun x => (Plane.first x,Plane.second x),by fun_prop⟩

theorem diagonal_homotopy : twoProjections.Homotopic diag := by
  obtain ⟨a⟩ := first_homotopic
  obtain ⟨b⟩ := second_homotopic
  exact ⟨{ toFun := fun p => (a p,b p)
           continuous_toFun := a.continuous.prodMk b.continuous
           map_zero_left := fun x => Prod.ext (a.apply_zero x) (b.apply_zero x)
           map_one_left := fun x => Prod.ext (a.apply_one x) (b.apply_one x) }⟩

theorem plane_square (u : Red HP2 R 4) :
    value (cup u.co u.co) = value (Red.pre p (upperProduct u)).co := by
  have h := (u.closed.cross_closed u.closed).homotopic diagonal_homotopy
  simp only [cross,pull_cup,pull_pull] at h
  have e : Exact (cup u.co u.co - paired u) := by
    change Exact (cup (pull id u.co) (pull id u.co) - paired u) at h
    rwa [pull_id] at h
  change _ = value (pull p.f (pull Plane.upper.f (chartClass u).co))
  rw [pull_pull]
  exact (eq_value.mpr e).trans (intersection_formula u).eq_value.symm

theorem plane_sq_four (u : Red HP2 F₂ 4) : SqFour u (Red.pre p (upperProduct u)) := by
  refine ⟨plane_lower_squares u,?_⟩
  rw [Red.square_top]
  exact plane_square u

theorem slice_strong (u : Red HP2 R 4) (h : Strong (pull CellMap.low.f u.co)) :
    Strong (sliceClass u).co := by
  have e : CellMap.low.f.Homotopic slice.f :=
    (taper.homotopic.symm.comp (ContinuousMap.Homotopic.refl CellMap.low.f))
  exact Strong.of_homotopy u.closed h e

theorem upperProduct_strong (u : Red HP2 R 4) (h : Strong (pull CellMap.low.f u.co)) :
    Strong (pull CellMap.high.f (upperProduct u).co) := by
  letI : CompactSpace HopfCone.S7 := seven_compact
  letI : CompactSpace UpperSphere.Space := Quot.compactSpace
  have e : Strong (chartClass u).co :=
    (sliceClass u).smash_strong _ (slice_strong u h) (slice_strong u h)
  have f : Strong (upperProduct u).co :=
    Red.by_homeo (D := U) identify (chartClass u) e
  have g : Strong (pull UpperSphere.homeo (upperProduct u).co) := by
    apply Strong.of_pull (f := UpperSphere.homeo.symm) _ UpperSphere.homeo.symm.continuous
      ((upperProduct u).closed.pull UpperSphere.homeo.continuous)
    rw [pull_pull,show UpperSphere.homeo ∘ UpperSphere.homeo.symm = id from
      funext UpperSphere.homeo.apply_symm_apply,pull_id]
    exact f
  have a := Strong.of_homotopy (upperProduct u).closed g UpperSphere.high_homotopic.homotopic.symm
  change Strong (pull (CellMap.high.f ∘ UpperSphere.reduce) (upperProduct u).co) at a
  rw [← pull_pull] at a
  exact a.of_pull UpperSphere.reduce.continuous ((upperProduct u).closed.pull CellMap.high.f.continuous)

theorem upperProduct_integral {u : Red HP2 R 4} (h : IntegrallyClosed u) :
    IntegrallyClosed (upperProduct u) :=
  ((h.pre slice).smash (h.pre slice)).pre Plane.upper

end Barratt.AS

end
