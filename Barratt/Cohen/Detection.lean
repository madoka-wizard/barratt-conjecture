import Barratt.Cohen.Labels
import Barratt.Cohen.Spin

/-! The two descriptions of the fourth obstruction are based
homotopic as maps out of the fourth smash power. -/
noncomputable section
namespace Barratt.Cohen

open Height LoopFam
attribute [local instance] Y_compact Y_t2 X_t2

def s23 : σ := Equiv.swap 1 2
def s34 : σ := Equiv.swap 2 3
def s423 : σ := Equiv.swap 1 3 * s34

theorem indexing :
    List.map (fun p : σ => [p 0,p 1,p 2,p 3])
      [1,s34,s23,s23*s34,s423,s423*s34] =
      [[0,1,2,3],[0,1,3,2],[0,2,1,3],[0,2,3,1],[0,3,1,2],[0,3,2,1]] := by
  rfl

def both (p : σ) := mul (read LY p) (read LY (p*s34))

def sixWords := mul (mul (both 1) (both s23)) (both s423)
def threePairs := mul (mul (read MY 1) (read MY s23)) (read MY s423)

theorem both_base (p : σ) : both p W.pt = Path.refl X.pt :=
  mul_base (read_base _ _) (read_base _ _)

theorem sixWords_base : sixWords W.pt = Path.refl X.pt :=
  mul_base (mul_base (both_base _) (both_base _)) (both_base _)

theorem threePairs_base : threePairs W.pt = Path.refl X.pt :=
  mul_base (mul_base (read_base _ _) (read_base _ _)) (read_base _ _)

theorem pull_six : pre (q Y 4) X (cls sixWords) =
    sumL (F.letter 0) (F.letter 1) (F.letter 2) (F.letter 3) := by
  simp only [sixWords,both,cls_mul,map_mul,readL]
  rfl

theorem pull_three : pre (q Y 4) X (cls threePairs) =
    sumM (F.letter 0) (F.letter 1) (F.letter 2) (F.letter 3) := by
  simp only [threePairs,cls_mul,map_mul,readM]
  rfl

def twiceSix := mul sixWords sixWords
def theta4 := mul threePairs threePairs

theorem theta4_base : theta4 W.pt = Path.refl X.pt := mul_base threePairs_base threePairs_base

theorem theta4_cls : cls theta4 = cls threePairs ^ 2 := by rw [theta4,cls_mul,sq]
theorem twiceSix_cls : cls twiceSix = cls sixWords ^ 2 := by rw [twiceSix,cls_mul,sq]

theorem theta_rel : twiceSix.HomotopicRel theta4 {W.pt} := by
  apply smash_rel Collar.mixed twiceSix theta4 (mul_base sixWords_base sixWords_base) theta4_base
  rw [← pre_cls,← pre_cls,twiceSix_cls,theta4_cls,map_pow,map_pow,pull_six,pull_three]
  exact doubles F 0 1 2 3 (letter_four _)

theorem theta4_six : cls theta4 = cls sixWords ^ 2 := by
  rw [← twiceSix_cls]
  exact (cls_of_homotopic theta_rel.homotopic).symm

theorem threePairs_four : cls threePairs ^ 4 = 1 := by
  let f := mul theta4 theta4
  have E : cls f = cls threePairs ^ 4 := by
    rw [show (4:ℕ) = 2*2 from rfl, pow_mul,← theta4_cls,sq]
    exact cls_mul _ _
  rw [← E]
  apply cls_of_homotopic (g := unit _ X)
  apply ContinuousMap.HomotopicRel.homotopic (S := {W.pt})
  apply smash_rel Collar.mixed f (unit _ X) (mul_base theta4_base theta4_base) rfl
  rw [← pre_cls,E,map_pow,pull_three]
  exact order_sumM F 0 1 2 3 (letter_four _)

theorem theta4_two : cls theta4 ^ 2 = 1 := by
  rw [theta4_cls,← pow_mul]
  exact threePairs_four

end Barratt.Cohen

end

/-! The quotient formula for the fourth stage. The same 101-sphere
detects the obstruction and realizes the order of the three pairings. -/
noncomputable section
namespace Barratt.Cohen

open Height LoopFam Cellular Reduced CubeMap
attribute [local instance] Y_compact Y_t2 X_t2 AS.sphere_compact AS.cube_t2

def Q4 : C(St Y 4,W.carrier) := Q Y 4

theorem fourth_tuple : pre (proj Y 4) X (cls (stageEval 4)) = F.word [0,1,2,3] := by
  haveI : T2Space Z.sus.sus.carrier := X_t2
  haveI : CompactSpace Z.sus.carrier := Y_compact
  haveI : T2Space Z.sus.carrier := Y_t2
  let l := List.ofFn (id : Fin 4 → Fin 4)
  have e : (incl Y 4).f.comp (proj Y 4) = indexed Y l := by
    apply ContinuousMap.ext
    intro x
    change word Y (List.ofFn x) = word Y ((List.ofFn id).map x)
    rw [List.map_ofFn,Function.comp_id]
  rw [pre_cls]
  change cls ((eval Collar.mixed).comp ((incl Y 4).f.comp (proj Y 4))) = _
  rw [e]
  exact eval_indexed Z Collar.mixed l

theorem fourth : cls (stageEval 4) ^ 8 = cls (theta4.comp Q4) := by
  apply pull_injective Collar.mixed 4 X
  rw [map_pow,fourth_tuple,pre_cls,ContinuousMap.comp_assoc,Q4,Q_proj,← pre_cls,
    theta4_cls,map_pow,pull_three]
  exact formula F 0 1 2 3 (by decide) letter_four

theorem theta4_ne : cls theta4 ≠ 1 := by
  intro h
  apply fourth_ne
  rw [fourth,← pre_cls,h,map_one]

theorem theta4_order : orderOf (cls theta4) = 2 :=
  orderOf_eq_prime_pow (p := 2) (n := 0) (by simpa using theta4_ne) theta4_two

theorem threePairs_order : orderOf (cls threePairs) = 4 :=
  orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa only [theta4_cls,pow_one] using theta4_ne)
    threePairs_four

theorem sixWords_order : orderOf (cls sixWords) = 4 := by
  apply orderOf_eq_prime_pow (p := 2) (n := 1)
  · rw [pow_one,← theta4_six]; exact theta4_ne
  · rw [pow_succ,pow_one,pow_mul,← theta4_six]
    exact theta4_two

theorem value {V : Type} [TopologicalSpace V] (f : C(V,St Y 4)) :
    cls ((stageEval 4).comp f) ^ 8 = cls (theta4.comp (Q4.comp f)) := by
  rw [← pre_cls,← map_pow,fourth,pre_cls,ContinuousMap.comp_assoc]

theorem nonzero : cls original ^ 8 ≠ 1 :=
  Cellular.detects (Actual.construction.sphere Actual.filling) Actual.eight_nonzero

theorem detected : ∃ f : C(K,St Y 4),
    cls original = cls ((stageEval 4).comp f) ∧
    cls (theta4.comp (Q4.comp f)) = cls original ^ 8 ∧
    orderOf (cls (theta4.comp (Q4.comp f))) = 2 ∧
    orderOf (cls (threePairs.comp (Q4.comp f))) = 4 := by
  obtain ⟨f,h⟩ := through
  have e := (value f).symm.trans (congrArg (fun z => z ^ 8) h.symm)
  have n : cls (theta4.comp (Q4.comp f)) ≠ 1 := e ▸ nonzero
  refine ⟨f,h,e,orderOf_eq_prime_pow (p := 2) (n := 0) (by simpa using n)
    (pre_power _ _ theta4_two),orderOf_eq_prime_pow (p := 2) (n := 1) ?_
    (pre_power _ _ threePairs_four)⟩
  rw [pow_one,← pre_cls,← map_pow,← theta4_cls,pre_cls]
  exact n

end Barratt.Cohen

end

/-! The representative, quotient formula and detection square all
have pointed homotopies. -/
noncomputable section
namespace Barratt.Cohen

open Height LoopFam Cellular Reduced CubeMap
open scoped unitInterval

theorem mark {A E : Based} (c : PointCollar A) (f : C(A.carrier,E.carrier))
    (p : Path (f A.pt) E.pt) : ∃ g : A.Map E, f.Homotopic g.f := by
  let k := f.comp (shave c)
  have h : f.Homotopic k :=
    ⟨{ toFun := fun z => f (c.move (z.2,z.1)),continuous_toFun := by fun_prop
       map_zero_left := fun x => congrArg f (c.start x),map_one_left := fun _ => rfl }⟩
  have P (x : A.carrier) (hx : (c.cut x:ℝ) ≤ 1/2) : k x = f A.pt := by
    refine congrArg f (c.final x ?_)
    intro e
    rw [e] at hx
    norm_num at hx
  let H : C(I × A.carrier,E.carrier) :=
    ⟨fun z => if (c.cut z.2:ℝ) ≤ 1/2 then p (clip (z.1.val - 2 * (c.cut z.2:ℝ))) else k z.2,
      continuous_if_le (by fun_prop) continuous_const
        (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)) (by
          intro z hz
          rw [clip_lo (by linarith [z.1.property.2]),p.source,P _ hz.le])⟩
  refine ⟨⟨H.curry 1,?_⟩,h.trans ⟨{ toContinuousMap := H,map_zero_left := ?_, map_one_left := fun _ => rfl }⟩⟩
  · change H (1,A.pt) = E.pt
    simp [H,c.zero _ rfl,clip_hi]
  · intro x
    simp only [H]
    split
    · rw [clip_lo (by change (0:ℝ) - 2 * (c.cut x:ℝ) ≤ 0; linarith [(c.cut x).property.1]),p.source,P _ ‹_›]
    · rfl

attribute [local instance] Y_compact Y_t2 X_t2 AS.sphere_compact AS.cube_t2

abbrev S := CubeMap.sphere Sphere.I101
abbrev J4 := stage Y 4
def cS : PointCollar S := Collar.sphere (universal (N := Sphere.I101)) (AS.universal_good _)

theorem stage_connected (m : ℕ) : PathConnectedSpace (St Y m) := by
  haveI : PathConnectedSpace Y.carrier := Z.sus_pathConnected
  haveI : PathConnectedSpace (Tups Y m) :=
    ⟨⟨fun _ => Y.pt⟩,fun x y => ⟨Path.pi (fun i => PathConnectedSpace.somePath (x i) (y i))⟩⟩
  exact (proj_surj Y m).pathConnectedSpace (proj Y m).continuous

theorem stage_base (m : ℕ) : stageEval m (stage Y m).pt = Path.refl X.pt := eval_one _

theorem Q4_pt : Q4 J4.pt = W.pt := Q_below (m := 3) (stage Y 4).pt (Nat.zero_le _)

theorem original_pt : original S.pt = Path.refl X.pt :=
  (CubeMap.descend (adjoint (Actual.construction.sphere Actual.filling))).base

theorem pointed_through : ∃ f : S.Map J4,
    original.HomotopicRel ((stageEval 4).comp f.f) {S.pt} := by
  obtain ⟨u,hu⟩ := through
  haveI : PathConnectedSpace J4.carrier := stage_connected 4
  obtain ⟨f,h⟩ := mark (E := J4) cS u (PathConnectedSpace.somePath _ _)
  refine ⟨f,(point_iff cS _ _ original_pt ((congrArg (stageEval 4) f.base).trans
    (stage_base 4))).mpr ?_⟩
  exact hu.trans (cls_of_homotopic ((ContinuousMap.Homotopic.refl _).comp h))

theorem pointed_fourth :
    ((Double.powerMap X 8).comp (stageEval 4)).HomotopicRel (theta4.comp Q4) {J4.pt} := by
  apply (point_iff (stageCollar Collar.mixed 4) _ _ _ _).mpr
  · rw [Double.power_family,fourth]
  · exact (congrArg (Double.powerMap X 8) (stage_base 4)).trans (Double.power_at_base _ _)
  · exact (congrArg theta4 Q4_pt).trans theta4_base

theorem pointed_third (m : ℕ) (hm : m ≤ 3) :
    ((Double.powerMap X 8).comp (stageEval m)).HomotopicRel (unit _ X) {(stage Y m).pt} := by
  apply (point_iff (stageCollar Collar.mixed m) _ _ _ rfl).mpr
  · rw [Double.power_family,cls_unit]
    exact third m hm
  · exact (congrArg (Double.powerMap X 8) (stage_base m)).trans (Double.power_at_base _ _)

theorem pointed_detection : ∃ f : S.Map J4,
    original.HomotopicRel ((stageEval 4).comp f.f) {S.pt} ∧
    ((Double.powerMap X 8).comp original).HomotopicRel
      (theta4.comp (Q4.comp f.f)) {S.pt} ∧ cls (theta4.comp (Q4.comp f.f)) ≠ 1 := by
  obtain ⟨f,h⟩ := pointed_through
  have e := (congrArg (fun z => z ^ 8) (cls_of_homotopic h.homotopic)).trans (value f.f)
  refine ⟨f,h,(point_iff cS _ _ ?_ ?_).mpr ?_,e ▸ nonzero⟩
  · exact (congrArg (Double.powerMap X 8) original_pt).trans (Double.power_at_base _ _)
  · exact (congrArg theta4 ((congrArg Q4 f.base).trans Q4_pt)).trans theta4_base
  · rw [Double.power_family];exact e

end Barratt.Cohen

end

/-! Looping at the second cube coordinate is faithful on based
sphere maps. The double adjoint of the original sphere is tracked
without any change of the source coordinates. -/
noncomputable section
namespace Barratt.Cohen

namespace Second
open Height LoopFam CubeMap Sphere
open scoped unitInterval
attribute [local instance] AS.sphere_compact AS.cube_t2

def slice : LoopFam Double.S100.carrier S := Double.family universal
theorem slice_base : slice Double.S100.pt = Path.refl S.pt := Double.family_base _

def tilted (f : S.Map J4) : LoopFam Double.S100.carrier J4 := push f slice

theorem tilted_base (f : S.Map J4) : tilted f Double.S100.pt = Path.refl J4.pt :=
  (congrArg (loopMap f).f slice_base).trans (loopMap f).base

theorem unroll (E : Based) (p : S.Map E) :
    push p slice = Double.family (post p universal) := by
  apply ContinuousMap.ext
  intro x
  refine Quot.inductionOn x ?_
  intro y
  apply Path.ext
  rfl

theorem roll (p : LoopFam K X) (h : p S.pt = Path.refl X.pt)
    (e : cls (spin slice p h) = 1) : cls p = 1 := by
  let f : S.Map (loops X) := ⟨p,h⟩
  have P : cl (post f universal) = 1 := by
    apply Double.null
    rw [← unroll]
    exact e
  obtain ⟨k⟩ := (null_iff (post f universal)).mp P
  let L : C((I101 → I) × I,Path X.pt X.pt) := ⟨fun z => k z.2 z.1,by fun_prop⟩
  let V : C(K,C(I,Path X.pt X.pt)) :=
    ⟨Quot.lift L.curry (by
      intro x y he
      apply ContinuousMap.ext
      intro s
      exact ((k s).property x he.1).trans ((k s).property y he.2).symm),
      continuous_quot_lift _ L.curry.continuous⟩
  have E (x : K) (s : I) : V x s = (CubeMap.descend (k s)).f x :=
    Quot.inductionOn x fun _ => rfl
  apply cls_of_homotopic (g := unit _ X)
  refine ⟨{ toFun := fun z => V z.2 z.1,continuous_toFun := by fun_prop
            map_zero_left := ?_,map_one_left := ?_ }⟩
  · intro x
    rw [E,k.source]
    exact Quot.inductionOn x fun _ => rfl
  · intro x
    rw [E,k.target]
    exact Quot.inductionOn x fun _ => rfl

theorem original_slice : spin slice original original_pt = Double.a := by
  let f : S.Map (loops X) := ⟨original,original_pt⟩
  exact unroll _ f

end Second

end Barratt.Cohen

end
