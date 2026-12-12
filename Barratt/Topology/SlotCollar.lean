import Barratt.Topology.SusChart
import Barratt.Topology.Frames
import Barratt.Topology.ExtendCollar
import Barratt.Projective.HopfCell

/-!
# The three elementary sphere parametrizations

The angular parametrization and both quaternionic frames are onto, identify
the boundary with the base point, and have singleton fibres elsewhere.
-/

noncomputable section
namespace Barratt.Chart
open CubeMap
open scoped unitInterval OnePoint Real

def S4 : Based := ⟨HopfCone.S4, ∞⟩
def S7 : Based := ⟨HopfCone.S7, HopfCone.base7⟩

def four : Rep (Fin 4) S4 := ⟨Frames.four, Frames.four_boundary⟩
def seven : Rep (Fin 7) S7 :=
  ⟨Frames.seven, fun y hy => Subtype.ext (Frames.seven_boundary y hy)⟩

def one : Rep Unit S1 :=
  ⟨⟨fun y => Slot.circle (y ()), Slot.circle.continuous.comp (continuous_apply ())⟩, by
    rintro y ⟨⟨⟩,hy⟩
    change Slot.circle (y ()) = 1
    rcases hy with he | he <;> rw [he] <;> simp⟩

theorem four_apply (y : Fin 4 → I) : four y = Frames.four y := rfl

theorem seven_apply (y : Fin 7 → I) : seven y = Frames.seven y := rfl

theorem one_apply (y : Unit → I) : one y = Slot.circle (y ()) := rfl

private theorem of_fibres {N : Type} [Nonempty N] {D : Based} (g : Rep N D)
    (hs : Function.Surjective g)
    (he : ∀ x y, g x = g y → x = y ∨ x ∈ Cube.boundary N ∧ y ∈ Cube.boundary N) :
    Good g := by
  refine ⟨hs, ?_, ?_⟩
  · intro x
    refine ⟨fun h => ?_, g.property x⟩
    have hz : (fun _ : N => (0:I)) ∈ Cube.boundary N := ⟨Classical.arbitrary N, .inl rfl⟩
    rcases he x _ (h.trans (g.property _ hz).symm) with h' | hb
    · rw [h']
      exact hz
    · exact hb.1
  · intro x y heq hn
    exact (he x y heq).resolve_right (fun h => hn (g.property x h.1))

theorem four_good : Good four :=
  of_fibres four Frames.four_surjective fun x y => (Frames.four_eq_iff x y).mp

theorem seven_good : Good seven :=
  of_fibres seven Frames.seven_surjective fun x y => (Frames.seven_eq_iff x y).mp

theorem circle_surjective : Function.Surjective Slot.circle := by
  intro z
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective z
  let t := θ / (2 * π)
  have hp : (0 : ℝ) < 2 * π := by positivity
  refine ⟨⟨Int.fract t, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  change Circle.exp (2 * π * Int.fract t) = z
  rw [← hθ, Circle.exp_eq_exp]
  refine ⟨-⌊t⌋, ?_⟩
  rw [Int.cast_neg, Int.fract, mul_sub, show 2 * π * t = θ from mul_div_cancel₀ _ hp.ne']
  ring

private theorem circle_eq {x y : I} (h : Slot.circle x = Slot.circle y) :
    x = y ∨ (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  have hp : (0 : ℝ) < 2 * π := by positivity
  have he : (x : ℝ) = y + (m : ℝ) := by
    apply mul_left_cancel₀ hp.ne'
    rw [mul_add, mul_comm (2 * π) (m : ℝ)]
    exact hm
  have hx := x.property
  have hy := y.property
  rcases lt_trichotomy m 0 with hn | hz | hp'
  · have hk : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    right
    exact ⟨.inl (Subtype.ext (show (x : ℝ) = 0 by linarith [hx.1,hy.2])),
      .inr (Subtype.ext (show (y : ℝ) = 1 by linarith [hx.1,hy.2]))⟩
  · left
    exact Subtype.ext (by simpa [hz] using he)
  · have hk : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    right
    exact ⟨.inr (Subtype.ext (show (x : ℝ) = 1 by linarith [hx.2,hy.1])),
      .inl (Subtype.ext (show (y : ℝ) = 0 by linarith [hx.2,hy.1]))⟩

theorem one_good : Good one := by
  apply of_fibres
  · intro z
    obtain ⟨t,ht⟩ := circle_surjective z
    exact ⟨fun _ => t, ht⟩
  · intro x y he
    rcases circle_eq (x := x ()) (y := y ()) he with h | h
    · left
      funext i
      cases i
      exact h
    · exact .inr ⟨⟨(),h.1⟩,⟨(),h.2⟩⟩

end Barratt.Chart

end

/-! A distinguished-point neighborhood deformation on any cubically
parametrized sphere, including the bottom circle and HP¹. -/
noncomputable section
namespace Barratt.Collar
open CubeMap Topology
open scoped unitInterval


variable {D : Based} {N : Type} [Fintype N] [T2Space D.carrier]

def sphere (g : Rep N D) (hg : Chart.Good g) : PointCollar D := by
  let V : C((N → I),I) := ⟨fun y => ∏ i, interval.cut (y i), by fun_prop⟩
  let H : C((N → I) × I,D.carrier) :=
    ⟨fun p => g (fun i => interval.move (p.1 i,p.2)), by fun_prop⟩
  have side (y : N → I) (h : g y = D.pt) : V y = 0 := by
    obtain ⟨i,hi⟩ := (hg.2.1 y).mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (interval.zero _ hi)
  have fixed (y : N → I) (h : g y = D.pt) (s : I) : H.curry y s = D.pt := by
    obtain ⟨i,hi⟩ := (hg.2.1 y).mp h
    refine g.property _ ⟨i, ?_⟩
    change interval.move (y i,s) = 0 ∨ interval.move (y i,s) = 1
    rwa [interval.fixed _ hi]
  have hq : IsQuotientMap g.val := g.val.continuous.isClosedMap.isQuotientMap
    g.val.continuous hg.1
  have fv : Function.FactorsThrough V g.val := by
    intro x y he
    change g x = g y at he
    by_cases h : g x = D.pt
    · exact (side _ h).trans (side _ (he.symm.trans h)).symm
    · rw [hg.2.2 x y he h]
  let v := hq.lift V fv
  have ff : Function.FactorsThrough H.curry g.val := by
    intro x y he
    change g x = g y at he
    by_cases h : g x = D.pt
    · exact ContinuousMap.ext fun s => (fixed _ h s).trans (fixed _ (he.symm.trans h) s).symm
    · rw [hg.2.2 x y he h]
  let f := hq.lift H.curry ff
  have hv (y : N → I) : v (g y) = V y := DFunLike.congr_fun (hq.lift_comp V fv) y
  have hf (y : N → I) : f (g y) = H.curry y := DFunLike.congr_fun (hq.lift_comp H.curry ff) y
  refine ⟨v,f.uncurry,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := hg.1 x
    change f (g y) 0 = g y
    rw [hf]
    exact congrArg g (funext fun i => interval.start (y i))
  · intro x hx
    obtain ⟨y,rfl⟩ := hg.1 x
    exact (hv y).trans (side y hx)
  · intro x hx s
    obtain ⟨y,rfl⟩ := hg.1 x
    change f (g y) s = g y
    rw [hf,fixed _ hx, hx]
  · intro x h
    obtain ⟨y,rfl⟩ := hg.1 x
    change f (g y) 1 = D.pt
    rw [hf]
    rw [hv] at h
    obtain ⟨i,hi⟩ : ∃ i, interval.cut (y i) ≠ 1 := by
      by_contra! h'
      exact h (Finset.prod_eq_one fun i _ => h' i)
    exact g.property (fun j => interval.move (y j,1)) ⟨i,interval.final _ hi⟩

def circle : PointCollar S1 := by
  letI : T2Space S1.carrier := inferInstanceAs (T2Space Circle)
  exact sphere Chart.one Chart.one_good

def projectiveLine : PointCollar Chart.S4 := by
  letI : T2Space Chart.S4.carrier := inferInstanceAs (T2Space HopfCone.S4)
  exact sphere Chart.four Chart.four_good

end Barratt.Collar

end

/-! A deformation onto the lower circle of the reduced Moore cone.
The time in the circle direction goes to zero at the attaching end. -/
noncomputable section
namespace Barratt.Collar
open scoped unitInterval
open Topology

theorem bottom_embedding : IsEmbedding bottom.f := by
  letI : CompactSpace S1.carrier := inferInstanceAs (CompactSpace Circle)
  letI := Moore2_t2
  let v : Circle ⊕ I × Circle → Circle := Sum.elim id
    (fun p => if p.1 = 0 then p.2 ^ 4 else 1)
  have he (x y) (h : ConeRel x y) : v x = v y := by
    cases h <;> simp [v]
  let r : Moore2.carrier → Circle := Quot.lift v he
  exact (bottom.f.continuous.isClosedEmbedding
    (show Function.Injective bottom.f from fun _ _ h => congrArg r h)).isEmbedding

def grow : C(I,I) :=
  ⟨fun t => Set.projIcc 0 1 zero_le_one (4 * (t:ℝ)),by fun_prop⟩

@[simp] theorem grow_zero : grow 0 = 0 := by simp [grow]

theorem grow_one (t : I) (h : 1/4 ≤ (t:ℝ)) : grow t = 1 :=
  Set.projIcc_of_right_le zero_le_one (by linarith)

private abbrev D := Circle ⊕ I × Circle

private def width0 : C(I × Circle,I) := ⟨fun p => intervalCut p.1 * circle.cut p.2,
  by change Continuous fun p : I × S1.carrier => intervalCut p.1 * circle.cut p.2
     fun_prop⟩

private def widthM : C(D,I) :=
  ⟨Sum.elim (fun _ => 0) width0, continuous_const.sumElim width0.continuous⟩

private theorem eq_width (a b) (h : ConeRel a b) : widthM a = widthM b := by
  cases h with
  | attach z => change intervalCut 0 * circle.cut z = 0; simp [intervalCut]
  | tip z => change intervalCut 1 * circle.cut z = 0; simp [intervalCut]
  | base t => change intervalCut t * circle.cut S1.pt = 0; rw [circle.zero _ rfl,mul_zero]

private def cell : C(I × Circle,Moore2.carrier) :=
  ⟨fun z => Quot.mk ConeRel (.inr z),continuous_quot_mk.comp continuous_inr⟩

private def move0 : C((I × Circle) × I,Moore2.carrier) :=
  ⟨fun z => cell (expand (z.1.1,z.2), circle.move (z.1.2,z.2 * grow z.1.1)),by
    exact cell.continuous.comp ((expand.continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
      (circle.move.continuous.comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_snd.mul (grow.continuous.comp (continuous_fst.comp continuous_fst))))))⟩

private def moveM : C(D,C(I,Moore2.carrier)) :=
  let f : C(Circle × I,Moore2.carrier) := ⟨fun z => bottom.f z.1,
    bottom.f.continuous.comp continuous_fst⟩
  ⟨Sum.elim f.curry move0.curry,f.curry.continuous.sumElim move0.curry.continuous⟩

private theorem eq_move (a b) (h : ConeRel a b) : moveM a = moveM b := by
  apply ContinuousMap.ext
  intro s
  cases h with
  | attach z =>
    change cell (expand (0,s),circle.move (z,s * grow 0)) = bottom.f (z ^ 4)
    rw [expand_left,grow_zero,mul_zero,circle.start]
    exact Quot.sound (.attach z)
  | tip z =>
    change cell (expand (1,s),_) = bottom.f S1.pt
    rw [expand_right]
    exact Quot.sound (.tip _)
  | base t =>
    change cell (_,circle.move (S1.pt,_)) = bottom.f S1.pt
    rw [circle.fixed _ rfl]
    exact Quot.sound (.base _)

private theorem end_cell (t : I) (z : Circle)
    (h : intervalCut t * circle.cut z ≠ 1) :
    moveM (.inr (t,z)) 1 ∈ Set.range bottom.f := by
  change cell (expand (t,1),circle.move (z,1 * grow t)) ∈ Set.range bottom.f
  rw [one_mul]
  by_cases lo : (t:ℝ) ≤ 1/4
  · rw [expand_left_end _ lo]
    exact ⟨_,(Quot.sound (.attach _)).symm⟩
  by_cases hi : 3/4 ≤ (t:ℝ)
  · rw [expand_right_end _ hi]
    exact ⟨S1.pt,(Quot.sound (.tip _)).symm⟩
  have hw : intervalCut t = 1 := by
    apply Set.projIcc_of_right_le zero_le_one
    rcases le_total (t:ℝ) (1-t) with hh|hh
    · rw [min_eq_left hh]; linarith
    · rw [min_eq_right hh]; linarith
  rw [hw,one_mul] at h
  rw [grow_one _ (le_of_not_ge lo),circle.final _ h]
  exact ⟨S1.pt,(Quot.sound (.base _)).symm⟩

def lowerCircle : Collar Moore2.carrier (Set.range bottom.f) := by
  let L : C(Moore2.carrier,C(I,Moore2.carrier)) :=
    ⟨Quot.lift moveM eq_move,continuous_quot_lift eq_move moveM.continuous⟩
  refine { cut := ⟨Quot.lift widthM eq_width,continuous_quot_lift eq_width widthM.continuous⟩,
           move := L.uncurry, start := ?_, zero := ?_, fixed := ?_, final := ?_ }
  · intro x
    refine Quot.inductionOn x ?_
    rintro (z|⟨t,z⟩)
    · rfl
    · change cell (expand (t,0),circle.move (z,0 * grow t)) = cell (t,z)
      rw [expand_zero,zero_mul,circle.start]
  · rintro _ ⟨z,rfl⟩; rfl
  · rintro _ ⟨z,rfl⟩ _; rfl
  · intro x
    refine Quot.inductionOn x ?_
    rintro (z|⟨t,z⟩) h
    · exact ⟨z,rfl⟩
    · exact end_cell t z h

def moore : PointCollar Moore2 := extend bottom lowerCircle bottom_embedding circle

theorem respects_bottom : Respects (pad circle) moore bottom.f :=
  respects_extend bottom lowerCircle bottom_embedding circle

end Barratt.Collar

end

/-! Basepoint deformations for the two sorts of letters. Compatibility
on the bottom holds as equality of maps, including the time parameter. -/
noncomputable section
namespace Barratt.Collar
open HopfCone Characteristic HopfCell
open scoped unitInterval

private abbrev E := S4 ⊕ I × S7

private def height : C(E,I) :=
  ⟨Sum.elim (fun _ => 0) (fun p => grow p.1),
    continuous_const.sumElim (grow.continuous.comp continuous_fst)⟩

private theorem eq_height (a b) (h : HopfCell.Rel a b) : height a = height b := by
  cases h with
  | attach q => exact grow_zero
  | tip q r => rfl

private def moveP : C(E,C(I,HP2.carrier)) :=
  let f : C(S4 × I,HP2.carrier) := ⟨fun z => lower z.1,by fun_prop⟩
  let g : C((I × S7) × I,HP2.carrier) :=
    ⟨fun z => top (expand (z.1.1,z.2),z.1.2),by fun_prop⟩
  ⟨Sum.elim f.curry g.curry,f.curry.continuous.sumElim g.curry.continuous⟩

private theorem eq_moveP (a b) (h : HopfCell.Rel a b) : moveP a = moveP b := by
  apply ContinuousMap.ext
  intro s
  cases h with
  | attach q =>
    change top (expand (0,s),q) = lower (hopf q)
    rw [expand_left,top_zero]
  | tip q r =>
    change top (expand (1,s),q) = top (expand (1,s),r)
    rw [expand_right,top_one q r]

private def H : C(Cone,C(I,HP2.carrier)) :=
  ⟨Quot.lift moveP eq_moveP,continuous_quot_lift eq_moveP moveP.continuous⟩
private def U : C(Cone,I) :=
  ⟨Quot.lift height eq_height,continuous_quot_lift eq_height height.continuous⟩

private theorem at_lower (z : S4) :
    homeo.symm (lower z) = Quot.mk HopfCell.Rel (.inl z) :=
  homeo.symm_apply_apply (Quot.mk HopfCell.Rel (.inl z))

def line : Collar HP2.carrier (Set.range lower) where
  cut := U.comp ⟨homeo.symm,homeo.symm.continuous⟩
  move := (H.comp ⟨homeo.symm,homeo.symm.continuous⟩).uncurry
  start := by
    intro x
    obtain ⟨p,rfl⟩ := homeo.surjective x
    change H (homeo.symm (homeo p)) 0 = homeo p
    rw [Homeomorph.symm_apply_apply]
    refine Quot.inductionOn p ?_
    rintro (z|⟨t,z⟩)
    · rfl
    · change top (expand (t,0),z) = top (t,z)
      rw [expand_zero]
  zero := by
    rintro _ ⟨z,rfl⟩
    change U (homeo.symm (lower z)) = 0
    rw [at_lower]; rfl
  fixed := by
    rintro _ ⟨z,rfl⟩ s
    change H (homeo.symm (lower z)) s = lower z
    rw [at_lower]; rfl
  final := by
    intro x
    obtain ⟨p,rfl⟩ := homeo.surjective x
    change U (homeo.symm (homeo p)) ≠ 1 → H (homeo.symm (homeo p)) 1 ∈ Set.range lower
    rw [Homeomorph.symm_apply_apply]
    refine Quot.inductionOn p ?_
    rintro (z|⟨t,z⟩) h
    · exact ⟨z,rfl⟩
    · change grow t ≠ 1 at h
      change top (expand (t,1),z) ∈ Set.range lower
      rw [expand_left_end _ (le_of_not_ge (fun e => h (grow_one _ e))),top_zero]
      exact ⟨_,rfl⟩

def projective : PointCollar HP2 :=
  extend (A := Chart.S4) (B := HP2) ⟨lower,lower_base⟩ line lower_embedding projectiveLine

def slot : PointCollar Slot.A := ((pad circle).smash projective).susp 18
def mixed : PointCollar Y := (moore.smash projective).susp 18

theorem respects_inc : Respects slot mixed Slot.inc.f :=
  (respects_bottom.smashRight (u := bottom) projective).suspMap
    (u := Based.smashRight bottom HP2) 18

end Barratt.Collar

end
