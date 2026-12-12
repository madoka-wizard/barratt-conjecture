import Barratt.AS.Upper

/-! Working with continuous paths of homogeneous coordinate formulas
on the quaternionic projective plane. -/
noncomputable section
namespace Barratt.Plane
open HopfCone
open scoped OnePoint Quaternion unitInterval

def Valid (a b c : ℍ) := a = 0 → b = 0 → c = 0 → False

def col (a b c : ℍ) (h : Valid a b c) : Columns :=
  ⟨fun i => if i = 0 then a else if i = 1 then b else c,
    fun he => h (congrFun he 0) (congrFun he 1) (congrFun he 2)⟩

def line (a b c : ℍ) (h : Valid a b c) : HP2.carrier := Quot.mk rightLine (col a b c h)

theorem valid (x : Columns) : Valid (x.val 0) (x.val 1) (x.val 2) := by
  intro a b c
  apply x.property
  funext i
  fin_cases i
  · exact a
  · exact b
  · exact c

theorem col_eta (x : Columns) :
    col (x.val 0) (x.val 1) (x.val 2) (valid x) = x := by
  apply Subtype.ext
  funext i; fin_cases i <;> rfl

theorem line_eq {a b c x y z : ℍ} {h h'} (ha : a = x) (hb : b = y) (hc : c = z) :
    line a b c h = line x y z h' := by subst x y z; rfl

theorem line_scale {a b c x y z : ℍ} {h h'} (q : ℍ) (hq : q ≠ 0)
    (ha : x = a*q) (hb : y = b*q) (hc : z = c*q) :
    line a b c h = line x y z h' := by
  apply Quot.sound
  refine ⟨q,hq,fun i => ?_⟩
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

theorem line_base {a : ℍ} {h} : line a 0 0 h = HP2.pt := by
  have hb : line 1 0 0 (fun e _ _ => one_ne_zero e) = HP2.pt := by
    apply congrArg (Quot.mk rightLine)
    apply Subtype.ext
    funext i; fin_cases i <;> rfl
  rw [← hb]
  exact (line_scale a (fun e => h e rfl rfl) (one_mul _).symm
    (zero_mul _).symm (zero_mul _).symm).symm

theorem line_lower {a b : ℍ} {h} : line a b 0 h = lower (ratio a b) := by
  unfold ratio
  split
  · subst b; exact line_base
  · rename_i hb
    change _ = line (a * b⁻¹) 1 0 (fun _ e _ => one_ne_zero e)
    exact (line_scale b hb (inv_mul_cancel_right₀ hb a).symm (one_mul _).symm
      (zero_mul _).symm).symm

theorem continuous_line {T : Type} [TopologicalSpace T] {a b c : T → ℍ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (h : ∀ t, Valid (a t) (b t) (c t)) : Continuous (fun t => line (a t) (b t) (c t) (h t)) := by
  apply continuous_quot_mk.comp
  unfold col
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

theorem lines (p : HP2.carrier) : ∃ a b c h, p = line a b c h := by
  refine Quot.inductionOn p fun x => ⟨_,_,_,valid x,?_⟩
  exact congrArg (Quot.mk rightLine) (col_eta x).symm

def coord (i : Fin 3) (x : Columns) := x.val i

@[fun_prop] theorem continuous_coord (i : Fin 3) : Continuous (coord i) :=
  (continuous_apply i).comp (show Continuous (fun x : Columns => x.val) from continuous_subtype_val)

structure Motion where
  a : Columns × I → ℍ
  b : Columns × I → ℍ
  c : Columns × I → ℍ
  ha : Continuous a
  hb : Continuous b
  hc : Continuous c
  ok : ∀ z, Valid (a z) (b z) (c z)
  respects : ∀ x y, rightLine x y → ∀ t : I,
    line (a (x,t)) (b (x,t)) (c (x,t)) (ok _) =
      line (a (y,t)) (b (y,t)) (c (y,t)) (ok _)
  start : ∀ x : Columns, line (a (x,0)) (b (x,0)) (c (x,0)) (ok _) = Quot.mk rightLine x

namespace Motion
variable (M : Motion)

def raw : C(Columns × I,HP2.carrier) :=
  ⟨_,continuous_line M.ha M.hb M.hc M.ok⟩

def path : C(HP2.carrier,C(I,HP2.carrier)) :=
  ⟨Quot.lift M.raw.curry (fun x y h => ContinuousMap.ext (M.respects x y h)),
    continuous_quot_lift _ M.raw.curry.continuous⟩

def finish : C(HP2.carrier,HP2.carrier) := ⟨fun x => M.path x 1,by fun_prop⟩

theorem finish_line (a b c : ℍ) (h : Valid a b c) :
    M.finish (line a b c h) = M.raw (col a b c h,1) := rfl

theorem homotopic : M.finish.Homotopic (ContinuousMap.id _) := by
  apply ContinuousMap.Homotopic.symm
  exact ⟨{ toFun := fun p => M.path p.2 p.1
           continuous_toFun := by fun_prop
           map_zero_left := fun x => Quot.inductionOn x M.start
           map_one_left := fun _ => rfl }⟩

end Motion
end Barratt.Plane

end

/-! The affine chart of HP² with its whole line at infinity collapsed
to the point of the one-point compactification. -/
noncomputable section
namespace Barratt.Plane
open HopfCone Set Topology Filter
open scoped OnePoint Quaternion Classical

def affine : C(ℍ × ℍ, HP2.carrier) :=
  ⟨_,continuous_line continuous_fst continuous_snd continuous_const
    (c := fun _ => 1) (fun _ _ _ e => one_ne_zero e)⟩

def projection (x : Columns) : Swap.U :=
  if x.val 2 = 0 then ∞ else ↑(x.val 0 * (x.val 2)⁻¹, x.val 1 * (x.val 2)⁻¹)

def chart : HP2.carrier → Swap.U :=
  Quot.lift projection (by
    rintro x y ⟨q,hq,e⟩
    unfold projection
    by_cases h : x.val 2 = 0
    · simp [e,h]
    · simp only [e,if_neg h,if_neg (mul_ne_zero h hq),mul_inv_rev,← mul_assoc,
        mul_inv_cancel_right₀ hq])

theorem chart_affine (z : ℍ × ℍ) : chart (affine z) = ↑z := by
  change (if (1 : ℍ) = 0 then (∞ : Swap.U) else ↑(z.1 * (1 : ℍ)⁻¹,z.2 * (1 : ℍ)⁻¹)) = _
  simp

theorem affine_line {a b c : ℍ} (h : Valid a b c) (hc : c ≠ 0) :
    affine (a * c⁻¹,b * c⁻¹) = line a b c h :=
  line_scale c hc (inv_mul_cancel_right₀ hc a).symm (inv_mul_cancel_right₀ hc b).symm
    (one_mul _).symm

theorem chart_lower (z : S4) : chart (lower z) = ∞ := by
  cases z using OnePoint.rec <;> exact if_pos rfl

theorem chart_cases (x : HP2.carrier) : (∃ z, x = lower z) ∨ ∃ z, x = affine z := by
  obtain ⟨a,b,c,h,rfl⟩ := lines x
  by_cases hc : c = 0
  · subst c; exact .inl ⟨_,line_lower⟩
  · exact .inr ⟨_,(affine_line h hc).symm⟩

theorem chart_image (S : Set Swap.U) (hS : ∞ ∉ S) :
    chart ⁻¹' S = affine '' (OnePoint.some ⁻¹' S) := by
  ext x
  constructor
  · intro h
    rcases chart_cases x with ⟨z,rfl⟩|⟨z,rfl⟩
    · exact (hS ((chart_lower z) ▸ (show chart (lower z) ∈ S from h))).elim
    · rw [mem_preimage,chart_affine] at h
      exact ⟨z,h,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    rw [mem_preimage,chart_affine]; exact ha

theorem projection_cont {x : Columns} (hx : x.val 2 ≠ 0) :
    ContinuousAt projection x := by
  let f : Columns → Swap.U := fun y => ↑(coord 0 y * (coord 2 y)⁻¹,coord 1 y * (coord 2 y)⁻¹)
  have hc : ContinuousAt f x := by
    have e := (continuous_coord 2).continuousAt.inv₀ (a := x) hx
    exact OnePoint.continuous_coe.continuousAt.comp
      (((continuous_coord 0).continuousAt.mul e).prodMk_nhds ((continuous_coord 1).continuousAt.mul e))
  apply hc.congr
  filter_upwards [(isOpen_ne_fun (continuous_coord 2) continuous_const).mem_nhds hx] with y hy
  exact (if_neg hy).symm

theorem continuous_chart : Continuous chart := by
  letI := HP2_t2
  apply continuous_def.mpr
  intro S hS
  by_cases h : ∞ ∈ S
  · rw [← isClosed_compl_iff,← preimage_compl,chart_image _ (not_not.mpr h),preimage_compl]
    exact (((OnePoint.isOpen_def.mp hS).1 h).image affine.continuous).isClosed
  · apply (isQuotientMap_quot_mk (r := rightLine)).isOpen_preimage.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have he : x.val 2 ≠ 0 := by
      intro hz
      change projection x ∈ S at hx
      rw [projection,if_pos hz] at hx
      exact h hx
    exact (projection_cont he).preimage_mem_nhds (hS.mem_nhds hx)

end Barratt.Plane

end

/-! Identifying the upper quotient with the smash of the two affine
coordinate lines, including its value on the quotient point. -/
noncomputable section
namespace Barratt.Plane
open HopfCone UpperSlot AS
open scoped OnePoint Quaternion

abbrev W := CellMap.S4.smash CellMap.S4

def factor : C(U.carrier, Swap.U) :=
  ⟨Quot.lift chart (by
    rintro x y ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
    rw [chart_lower,chart_lower]),continuous_quot_lift _ continuous_chart⟩

def restore (z : Swap.U) : U.carrier := Option.elim z U.pt fun a => p.f (affine a)

def chartHomeo : U.carrier ≃ₜ Swap.U := by
  letI := upper_compact
  let e : U.carrier ≃ Swap.U :=
    { toFun := factor
      invFun := restore
      left_inv := by
        intro u
        obtain ⟨x,rfl⟩ := p_surjective u
        change restore (chart x) = p.f x
        rcases chart_cases x with ⟨z,rfl⟩|⟨z,rfl⟩
        · rw [chart_lower,p_lower]; rfl
        · rw [chart_affine]; rfl
      right_inv := by
        intro z
        cases z using OnePoint.rec with
        | infty => exact chart_lower ∞
        | coe x => exact chart_affine x }
  exact Continuous.homeoOfEquivCompactToT2 (f := e) factor.continuous

def join (z : Swap.U) : W.carrier :=
  Option.elim z W.pt fun x => CellMap.S4.pair CellMap.S4 (↑x.1,↑x.2)

theorem join_pair (a b : S4) :
    join (Equator.combine (a,b)) = CellMap.S4.pair CellMap.S4 (a,b) := by
  cases a using OnePoint.rec with
  | infty => exact (CellMap.S4.pair_left _ _).symm
  | coe a =>
    cases b using OnePoint.rec with
    | infty => exact (CellMap.S4.pair_right _ _).symm
    | coe b => rfl

theorem join_cont : Continuous join := by
  apply Equator.quotient.continuous_iff.mpr
  rw [show join ∘ Equator.combine = ⇑(CellMap.S4.pair CellMap.S4) from
    funext fun _ => join_pair _ _]
  exact (CellMap.S4.pair _).continuous

def splitPair : W.carrier → Swap.U :=
  Quot.lift Equator.combine (by
    intro x y he
    have e (z : S4 × S4) (h : z.1 = ∞ ∨ z.2 = ∞) : Equator.combine z = ∞ := by
      rcases z with ⟨a,b⟩
      rcases (show a = ∞ ∨ b = ∞ from h) with rfl|rfl
      · exact Equator.combine_left _
      · exact Equator.combine_right _
    exact (e x he.1).trans (e y he.2).symm)

def joinHomeo : Swap.U ≃ₜ W.carrier := by
  letI := four_compact
  letI := four_t2
  letI := CellMap.S4.smash_t2 CellMap.S4
  let e : Swap.U ≃ W.carrier :=
    { toFun := join
      invFun := splitPair
      left_inv := by
        intro z
        cases z using OnePoint.rec <;> rfl
      right_inv := fun z => Quot.inductionOn z fun _ => join_pair _ _ }
  exact Continuous.homeoOfEquivCompactToT2 (f := e) join_cont

def identify : U.carrier ≃ₜ W.carrier := chartHomeo.trans joinHomeo
def upper : U.Map W := ⟨⟨identify,identify.continuous⟩,by
  change join (chart (lower ∞)) = W.pt
  rw [chart_lower]; rfl⟩
def productMap : HP2.Map W := Based.thenMap p upper

theorem product_lower (z : S4) : productMap.f (lower z) = W.pt := by
  change upper.f (p.f (lower z)) = _
  rw [p_lower,upper.base]

theorem product_affine (a b : ℍ) :
    productMap.f (affine (a,b)) = CellMap.S4.pair CellMap.S4 (↑a,↑b) := by
  change join (chart (affine (a,b))) = _
  rw [chart_affine]; rfl

end Barratt.Plane

end
