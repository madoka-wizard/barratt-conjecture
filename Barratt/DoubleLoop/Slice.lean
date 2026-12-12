import Barratt.Height.Sphere

/-! Slicing once more. A freely null family on the parameter sphere
is null relative to its marked point by normalization. -/
noncomputable section
namespace Barratt.Double

open scoped unitInterval
open CubeMap Sphere LoopFam
attribute [local instance] AS.cube_t2 AS.sphere_compact

abbrev I100 := { i : I101 // i ≠ dir }
instance nonempty : Nonempty I100 := ⟨⟨⟨2,by decide⟩,by decide⟩⟩

theorem dimension : Fintype.card I100 = 100 := by
  rw [Fintype.card_subtype_compl (fun i : I101 => i = dir)]
  simp

abbrev S100 := CubeMap.sphere I100

variable {D : Based}

def slice (g : Rep I101 D) (y : I100 → I) : Path D.pt D.pt where
  toFun t := GenLoop.toLoop dir g t y
  continuous_toFun := by fun_prop
  source' := by rw [Path.source]; rfl
  target' := by rw [Path.target]; rfl

def adj (g : Rep I101 D) : Rep I100 (loops D) := by
  refine ⟨⟨slice g,?_⟩,?_⟩
  · apply Path.continuous_uncurry_iff.mp
    change Continuous fun z : (I100 → I) × I => GenLoop.toLoop dir g z.2 z.1
    fun_prop
  · intro y h
    apply Path.ext
    funext t
    exact (GenLoop.toLoop dir g t).property _ h

def family (g : Rep I101 D) : LoopFam S100.carrier D :=
  (CubeMap.descend (adj g)).f

theorem at_cube (g : Rep I101 D) (y : I100 → I) (t : I) :
    family g (universal y) t = GenLoop.toLoop dir g t y := rfl

theorem family_base (g : Rep I101 D) : family g S100.pt = Path.refl D.pt :=
  (CubeMap.descend (adj g)).base

theorem family_mul (g k : Rep I101 D) :
    family (GenLoop.transAt dir g k) = mul (family g) (family k) := by
  apply ContinuousMap.ext
  intro x
  refine Quot.inductionOn x ?_
  intro y
  apply Path.ext
  funext t
  change family (GenLoop.transAt dir g k) (universal y) t =
    ((family g (universal y)).trans (family k (universal y))) t
  rw [at_cube,← GenLoop.fromLoop_trans_toLoop,GenLoop.to_from,Path.trans_apply,Path.trans_apply]
  split <;> rfl

theorem power (g : Rep I101 D) (k : ℕ) :
    cls (family (repeatDouble dir k g)) = cls (family g) ^ (2^k) := by
  induction k with
  | zero => simp [repeatDouble]
  | succ k ih => rw [repeatDouble,family_mul,cls_mul,ih,pow_succ,pow_mul,pow_two]

theorem null (g : Rep I101 D) (e : cls (family g) = 1) : cl g = 1 := by
  let c := Collar.sphere (universal (N := I100)) (AS.universal_good _)
  obtain ⟨H⟩ := Height.point_rel c (family g) (family_base g) e
  apply Quotient.sound
  change GenLoop.Homotopic g GenLoop.const
  apply GenLoop.homotopicFrom dir
  let u : C((I × I) × (I100 → I),D.carrier) :=
    ⟨fun z => H (z.1.1,universal z.2) z.1.2,by fun_prop⟩
  have side (z : I × I) (y : I100 → I) (hy : y ∈ Cube.boundary I100) :
      u (z,y) = D.pt := by
    change H (z.1,universal y) z.2 = _
    rw [H.eq_fst z.1 (show universal y ∈ {S100.pt} from universal.property _ hy),
      GenLoop.boundary universal _ hy,family_base]
    rfl
  refine ⟨{ toFun := fun z => ⟨u.curry z,side z⟩
            continuous_toFun := u.curry.continuous.subtype_mk _
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t
    apply GenLoop.ext
    intro y
    change H (0,universal y) t = _
    rw [H.apply_zero]
    rfl
  · intro t
    apply GenLoop.ext
    intro y
    change H (1,universal y) t = _
    rw [H.apply_one]
    rfl
  · rintro s t (rfl|rfl)
    · apply GenLoop.ext
      intro y
      change H (s,universal y) 0 = GenLoop.toLoop dir g 0 y
      rw [Path.source,Path.source]
      rfl
    · apply GenLoop.ext
      intro y
      change H (s,universal y) 1 = GenLoop.toLoop dir g 1 y
      rw [Path.target,Path.target]
      rfl


theorem family_const : family (D := D) GenLoop.const = unit _ D := by
  apply ContinuousMap.ext
  intro x
  exact Quot.inductionOn x (fun y => Path.ext rfl)

theorem of_null (g : Rep I101 D) (e : cl g = 1) : cls (family g) = 1 := by
  obtain ⟨p⟩ := (null_iff g).mp e
  let L : C((I100 → I) × I,Path D.pt D.pt) :=
    ⟨fun z => slice (p z.2) z.1,by
      apply Path.continuous_uncurry_iff.mp
      change Continuous (fun z : ((I100 → I) × I) × I =>
        GenLoop.toLoop dir (p z.1.2) z.2 z.1.1)
      simp only [GenLoop.toLoop_apply]
      fun_prop⟩
  let k : C(S100.carrier,C(I,Path D.pt D.pt)) := ⟨Quot.lift L.curry (by
    intro x y he
    apply ContinuousMap.ext
    intro s
    exact ((adj (p s)).property x he.1).trans ((adj (p s)).property y he.2).symm),
    continuous_quot_lift _ L.curry.continuous⟩
  have E (x : S100.carrier) (s : I) : k x s = family (p s) x :=
    Quot.inductionOn x fun _ => rfl
  suffices (family g).Homotopic (unit _ D) from (cls_of_homotopic this).trans cls_unit
  refine ⟨{ toFun := fun z => k z.2 z.1
            continuous_toFun := by fun_prop
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro x; rw [E,p.source]
  · intro x; rw [E,p.target,family_const]

theorem test (g : Rep I101 D) (k : ℕ) :
    cls (family g) ^ (2^k) = 1 ↔ cl g ^ (2^k) = 1 := by
  rw [← power,← cl_repeat dir]
  exact ⟨null _,of_null _⟩

end Barratt.Double
