import Barratt.Projective.HopfCone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Barratt.Topology.LocalCompact

/-!
# Comparison of the based filling with a characteristic map

The parameter s runs from the based filling to the usual characteristic
map of the top cell of the quaternionic projective plane. The homotopy is
relative to the attaching sphere. It is constant on the collapsed end
of each cone, though the value at the cone point is allowed to move.
-/

noncomputable section
namespace Barratt.Characteristic

open HopfCone
open scoped Quaternion OnePoint unitInterval

private def triple (a b c : ℍ) (h : a = 0 → b = 0 → c = 0 → False) : Columns :=
  ⟨fun i => if i = 0 then a else if i = 1 then b else c,
    fun he => h (congrFun he 0) (congrFun he 1) (congrFun he 2)⟩

private def point (a b c : ℍ) (h : a = 0 → b = 0 → c = 0 → False) : HP2.carrier :=
  Quot.mk rightLine (triple a b c h)

private theorem point_eq {a b c x y z : ℍ} {h h'} (ha : a = x) (hb : b = y) (hc : c = z) :
    point a b c h = point x y z h' := by
  subst x y z
  rfl

private def a (s t : I) (q : S7) : ℍ :=
  (1 - (t : ℝ)) • q.val.1 + (((t : ℝ) * (1 - (s : ℝ))) : ℝ)

private def b (t : I) (q : S7) : ℍ := (1 - (t : ℝ)) • q.val.2

private def c (s t : I) (q : S7) : ℍ :=
  (((t : ℝ) * ((1 - (s : ℝ)) * (1 - (t : ℝ)) * dist q base7 + (s : ℝ))) : ℝ)

private theorem valid (s t : I) (q : S7) :
    a s t q = 0 → b t q = 0 → c s t q = 0 → False := by
  intro ha hb hc
  have he : (t : ℝ) * ((1 - (s : ℝ)) * (1 - (t : ℝ)) * dist q base7 + (s : ℝ)) = 0 :=
    congrArg (fun z : ℍ => z.re) hc
  rcases mul_eq_zero.mp he with ht | h
  · have hq : q.val = 0 := Prod.ext (by simpa [a, ht] using ha) (by simpa [b, ht] using hb)
    have := q.property
    simp [hq] at this
  have hs : (s : ℝ) = 0 := by
    have hn := mul_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2)
      (sub_nonneg.mpr t.property.2)) (dist_nonneg (x := q) (y := base7))
    linarith [s.property.1]
  rw [hs, sub_zero, one_mul, add_zero] at h
  rcases mul_eq_zero.mp h with ht | hq
  · have ht' : (t : ℝ) = 1 := (sub_eq_zero.mp ht).symm
    simp [a,hs,ht'] at ha
  · rw [dist_eq_zero.mp hq] at ha
    change (1 - (t : ℝ)) • (1 : ℍ) + (((t : ℝ) * (1 - (s : ℝ)) : ℝ) : ℍ) = 0 at ha
    rw [hs, sub_zero, mul_one, ← Quaternion.coe_mul_eq_smul, mul_one,
        ← Quaternion.coe_add, sub_add_cancel, Quaternion.coe_one] at ha
    exact one_ne_zero ha

def deform : C(I × (I × S7), HP2.carrier) where
  toFun p := point (a p.1 p.2.1 p.2.2) (b p.2.1 p.2.2) (c p.1 p.2.1 p.2.2)
    (valid p.1 p.2.1 p.2.2)
  continuous_toFun := by
    apply continuous_quot_mk.comp
    unfold triple
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    by_cases h₀ : i = 0
    · simp only [if_pos h₀, a]
      exact Continuous.add (by fun_prop) (Quaternion.continuous_coe.comp (by fun_prop))
    by_cases h₁ : i = 1
    · simp only [if_neg h₀, if_pos h₁, b]
      fun_prop
    · simp only [if_neg h₀, if_neg h₁, c]
      exact Quaternion.continuous_coe.comp (by fun_prop)

theorem deform_start (t : I) (q : S7) : deform (0,t,q) = cone (t,q) := by
  change point (a 0 t q) (b t q) (c 0 t q) _ = point
    ((1 - (t : ℝ)) • q.val.1 + ((t : ℝ) : ℍ))
    ((1 - (t : ℝ)) • q.val.2)
    (((t : ℝ) * (1 - (t : ℝ)) * dist q base7 : ℝ) : ℍ)
    (by simpa [a,b,c,mul_assoc] using valid 0 t q)
  apply point_eq
  · simp [a]
  · rfl
  · simp [c, mul_assoc]

/-- The characteristic map with homogeneous coordinates
[(1−t) q₁, (1−t) q₂, t]. -/
def top : C(I × S7, HP2.carrier) := deform.curry 1

theorem deform_finish (t : I) (q : S7) : deform (1,t,q) = top (t,q) := rfl

theorem deform_zero (s : I) (q : S7) : deform (s,0,q) = lower (hopf q) := by
  rw [← cone_zero, ← deform_start]
  change point (a s 0 q) (b 0 q) (c s 0 q) _ = point (a 0 0 q) (b 0 q) (c 0 0 q) _
  exact point_eq (by simp [a]) rfl (by simp [c])

theorem deform_apex (s : I) (q r : S7) : deform (s,1,q) = deform (s,1,r) := by
  change point (a s 1 q) (b 1 q) (c s 1 q) _ = point (a s 1 r) (b 1 r) (c s 1 r) _
  exact point_eq (by simp [a]) (by simp [b]) (by simp [c])

theorem top_zero (q : S7) : top (0,q) = lower (hopf q) := deform_zero 1 q
theorem top_one (q r : S7) : top (1,q) = top (1,r) := deform_apex 1 q r

theorem cone_top : ContinuousMap.HomotopicRel cone top {p | p.1 = 0} := by
  refine ⟨{ toContinuousMap := deform
            map_zero_left := fun p => deform_start p.1 p.2
            map_one_left := fun p => deform_finish p.1 p.2
            prop' := ?_ }⟩
  rintro s ⟨t,q⟩ ht
  change t = 0 at ht
  subst t
  exact (deform_zero s q).trans (cone_zero q).symm

private theorem top_of_scale (t : I) (q : S7) (x : Columns) (z : ℍ) (hz : z ≠ 0)
    (h₀ : (1 - (t : ℝ)) • q.val.1 = x.val 0 * z)
    (h₁ : (1 - (t : ℝ)) • q.val.2 = x.val 1 * z)
    (h₂ : ((t : ℝ) : ℍ) = x.val 2 * z) : top (t,q) = Quot.mk rightLine x := by
  symm
  apply Quot.sound
  refine ⟨z,hz,fun i => ?_⟩
  change (if i = (0 : Fin 3) then a 1 t q else if i = 1 then b t q else c 1 t q) =
    x.val i * z
  fin_cases i
  · simpa [a] using h₀
  · simpa [b] using h₁
  · simpa [c] using h₂

private theorem scalar_ne {r : ℝ} (h : r ≠ 0) : (r : ℍ) ≠ 0 :=
  fun he => h (congrArg (fun z : ℍ => z.re) he)

private theorem direction (p : ℍ × ℍ) : ∃ q : S7, ‖p‖ • q.val = p := by
  by_cases hp : p = 0
  · exact ⟨base7, by simp [hp]⟩
  have hr := norm_ne_zero_iff.mpr hp
  have hs : (‖p‖⁻¹ : ℝ) • p ∈ Metric.sphere (0 : ℍ × ℍ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_nonneg (norm_nonneg p), inv_mul_cancel₀ hr]
  exact ⟨⟨_,hs⟩, smul_inv_smul₀ hr p⟩

/-- Every point has a representative in the closed cone. Off the lower
cell, normalize the third coordinate and use radial coordinates on ℍ². -/
theorem top_surjective : Function.Surjective top := by
  intro y
  refine Quot.inductionOn y ?_
  intro x
  by_cases hc : x.val 2 = 0
  · let p := (x.val 0, x.val 1)
    have hp : p ≠ 0 := by
      intro he
      apply x.property
      funext i
      fin_cases i
      · exact congrArg Prod.fst he
      · exact congrArg Prod.snd he
      · exact hc
    have hr := norm_ne_zero_iff.mpr hp
    obtain ⟨q,hq⟩ := direction p
    have hu : q.val = (‖p‖⁻¹ : ℝ) • p := by
      rw [← hq]
      simp [norm_smul, hr]
    refine ⟨(0,q), top_of_scale 0 q x _ (scalar_ne (inv_ne_zero hr)) ?_ ?_ ?_⟩
    · rw [Quaternion.mul_coe_eq_smul]
      simp [hu, p]
    · rw [Quaternion.mul_coe_eq_smul]
      simp [hu, p]
    · simp [hc]
  · let p := (x.val 0 * (x.val 2)⁻¹, x.val 1 * (x.val 2)⁻¹)
    obtain ⟨q,hq⟩ := direction p
    have hd : 0 < 1 + ‖p‖ := by positivity
    let t : I := ⟨1 / (1 + ‖p‖), (div_pos one_pos hd).le,
      (div_le_one hd).mpr (by linarith [norm_nonneg p])⟩
    have ht : (t : ℝ) ≠ 0 := (div_pos one_pos hd).ne'
    have ht' : 1 - (t : ℝ) = (t : ℝ) * ‖p‖ := by
      change 1 - 1 / (1 + ‖p‖) = 1 / (1 + ‖p‖) * ‖p‖
      field_simp
      ring
    have hu : (1 - (t : ℝ)) • q.val = (t : ℝ) • p := by rw [ht', mul_smul, hq]
    refine ⟨(t,q), top_of_scale t q x _ (mul_ne_zero (inv_ne_zero hc) (scalar_ne ht)) ?_ ?_ ?_⟩
    · rw [← mul_assoc, Quaternion.mul_coe_eq_smul]
      exact congrArg Prod.fst hu
    · rw [← mul_assoc, Quaternion.mul_coe_eq_smul]
      exact congrArg Prod.snd hu
    · rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]

private def lastZero : HP2.carrier → Prop :=
  Quot.lift (fun x : Columns => x.val 2 = 0) (by
    rintro x y ⟨z,hz,h⟩
    rw [h, mul_eq_zero]
    simp [hz])

theorem top_mem_lower_iff (t : I) (q : S7) :
    top (t,q) ∈ Set.range lower ↔ t = 0 := by
  constructor
  · rintro ⟨z,hz⟩
    have hl : lastZero (lower z) := by cases z using OnePoint.rec <;> rfl
    rw [hz] at hl
    change c 1 t q = 0 at hl
    have ht : ((t : ℝ) : ℍ) = 0 := by simpa [c] using hl
    exact Subtype.ext (congrArg (fun z : ℍ => z.re) ht)
  · rintro rfl
    exact ⟨hopf q, (top_zero q).symm⟩

theorem interior_image :
    top '' {p | p.1 ≠ 0} = (Set.range lower)ᶜ := by
  ext y
  constructor
  · rintro ⟨⟨t,q⟩,ht,rfl⟩
    exact fun h => ht ((top_mem_lower_iff t q).mp h)
  · intro hy
    obtain ⟨⟨t,q⟩,rfl⟩ := top_surjective y
    exact ⟨(t,q), fun h => hy ((top_mem_lower_iff t q).mpr h), rfl⟩

end Barratt.Characteristic

end

/-!
# The quaternionic projective plane is the mapping cone of the Hopf map

The cone here is unreduced. The sphere at parameter zero is identified
via the Hopf map with the lower projective line, and the sphere at one
collapses to a single tip. The inverse on the open cell is determined by
the norm and direction in the affine chart with third coordinate one.
-/

noncomputable section
namespace Barratt.HopfCell

open HopfCone Characteristic
open scoped Quaternion OnePoint unitInterval

inductive Rel : (S4 ⊕ I × S7) → (S4 ⊕ I × S7) → Prop
  | attach (q : S7) : Rel (.inr (0,q)) (.inl (hopf q))
  | tip (q r : S7) : Rel (.inr (1,q)) (.inr (1,r))

abbrev Cone := Quot Rel

private def formula : S4 ⊕ I × S7 → HP2.carrier := Sum.elim lower top

private theorem respects (x y) (h : Rel x y) : formula x = formula y := by
  cases h with
  | attach q => exact top_zero q
  | tip q r => exact top_one q r

def realize : C(Cone,HP2.carrier) :=
  ⟨Quot.lift formula respects,
    continuous_quot_lift respects (lower.continuous.sumElim top.continuous)⟩

theorem surjective : Function.Surjective realize := by
  intro y
  obtain ⟨p,hp⟩ := top_surjective y
  exact ⟨Quot.mk Rel (.inr p), hp⟩

/-! On the lower line, the ratios below are set to zero by the convention
for division by zero. No continuity of this auxiliary total function
is needed or claimed. -/

private def affine : HP2.carrier → ℍ × ℍ :=
  Quot.lift (fun x : Columns =>
    (x.val 0 * (x.val 2)⁻¹, x.val 1 * (x.val 2)⁻¹)) (by
      rintro x y ⟨z,hz,h⟩
      simp only [h, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right₀ hz])

private def radius (t : I) := (1 - (t : ℝ)) / (t : ℝ)

private theorem affine_top (t : I) (q : S7) :
    affine (top (t,q)) = radius t • q.val := by
  let e := (1 - ((1 : I) : ℝ))
  let z : ℍ := (((t : ℝ) * (e * (1 - (t : ℝ)) * dist q base7 + ((1 : I) : ℝ))) : ℝ)
  change (((1 - (t : ℝ)) • q.val.1 + (((t : ℝ) * e : ℝ) : ℍ)) * z⁻¹,
          ((1 - (t : ℝ)) • q.val.2) * z⁻¹) = _
  have hz : z = ((t : ℝ) : ℍ) := by simp [z,e]
  have he : (((t : ℝ) * e : ℝ) : ℍ) = 0 := by simp [e]
  rw [he, add_zero, hz, ← Quaternion.coe_inv, Quaternion.mul_coe_eq_smul,
      Quaternion.mul_coe_eq_smul, smul_smul, smul_smul, mul_comm (t : ℝ)⁻¹,
      ← div_eq_mul_inv]
  rfl

private theorem norm_affine (t : I) (q : S7) :
    ‖affine (top (t,q))‖ = radius t := by
  have hq : ‖q.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using q.property
  have hr : 0 ≤ radius t := div_nonneg (sub_nonneg.mpr t.property.2) t.property.1
  rw [affine_top, norm_smul, hq, Real.norm_eq_abs, abs_of_nonneg hr, mul_one]

/-- Away from the attaching sphere only the tip has multiple representatives. -/
theorem interior_equal {t u : I} {q r : S7} (ht : t ≠ 0) (hu : u ≠ 0)
    (h : top (t,q) = top (u,r)) : t = u ∧ (t = 1 ∨ q = r) := by
  have ht' : (t : ℝ) ≠ 0 := fun he => ht (Subtype.ext he)
  have hu' : (u : ℝ) ≠ 0 := fun he => hu (Subtype.ext he)
  have he : radius t = radius u := by rw [← norm_affine t q, h, norm_affine]
  have he' := (div_eq_div_iff ht' hu').mp he
  have htu : t = u := Subtype.ext (by nlinarith [he'])
  subst u
  refine ⟨rfl, ?_⟩
  by_cases hh : t = 1
  · exact Or.inl hh
  have hr : radius t ≠ 0 := div_ne_zero (sub_ne_zero.mpr
    (fun e => hh (Subtype.ext e.symm))) ht'
  have hd := congrArg affine h
  rw [affine_top, affine_top] at hd
  have hd' := congrArg (fun x : ℍ × ℍ => (radius t)⁻¹ • x) hd
  simp only [inv_smul_smul₀ hr] at hd'
  exact Or.inr (Subtype.ext hd')

private theorem attach_eq {t : I} {q : S7} {z : S4} (h : lower z = top (t,q)) :
    Quot.mk Rel (.inl z) = Quot.mk Rel (.inr (t,q)) := by
  have ht := (top_mem_lower_iff t q).mp ⟨z,h⟩
  subst t
  have hz := lower_injective (h.trans (top_zero q))
  subst z
  exact (Quot.sound (.attach q)).symm

private theorem top_eq {t u : I} {q r : S7} (h : top (t,q) = top (u,r)) :
    Quot.mk Rel (.inr (t,q)) = Quot.mk Rel (.inr (u,r)) := by
  by_cases ht : t = 0
  · subst t
    exact (Quot.sound (.attach q)).trans (attach_eq ((top_zero q).symm.trans h))
  by_cases hu : u = 0
  · subst u
    exact ((Quot.sound (.attach r)).trans (attach_eq ((top_zero r).symm.trans h.symm))).symm
  obtain ⟨rfl, ht' | hr⟩ := interior_equal ht hu h
  · subst t
    exact Quot.sound (.tip q r)
  · subst q
    rfl

theorem injective : Function.Injective realize := by
  intro x y
  refine Quot.inductionOn x (fun p => ?_)
  refine Quot.inductionOn y (fun r => ?_)
  rcases p with z | ⟨t,q⟩ <;> rcases r with w | ⟨u,v⟩ <;> intro h
  · exact congrArg (fun a => Quot.mk Rel (.inl a)) (lower_injective h)
  · exact attach_eq h
  · exact (attach_eq h.symm).symm
  · exact top_eq h

def homeo : Cone ≃ₜ HP2.carrier := by
  letI : CompactSpace S7 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  letI : T2Space HP2.carrier := HP2_t2
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective realize ⟨injective,surjective⟩) realize.continuous

theorem homeo_lower (z : S4) : homeo (Quot.mk Rel (.inl z)) = lower z := rfl
theorem homeo_top (p : I × S7) : homeo (Quot.mk Rel (.inr p)) = top p := rfl
theorem homeo_base : homeo (Quot.mk Rel (.inl ∞)) = HP2.pt := rfl

end Barratt.HopfCell

end
