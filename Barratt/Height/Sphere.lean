import Barratt.Height.Bounded
import Barratt.AS.Force
import Barratt.Loops.Equiv

/-! Return from free loop families to the cubical homotopy group.
One normalization makes nullhomotopies relative to the collapsed
boundary of the parameter cube. -/
noncomputable section
namespace Barratt.Height

open LoopFam CubeMap Sphere
open scoped unitInterval
attribute [local instance] AS.sphere_compact AS.cube_t2

variable {A D : Based}

theorem point_rel [LocallyCompactSpace A.carrier] (c : PointCollar A)
    (u : LoopFam A.carrier D) (p : u A.pt = Path.refl D.pt) (h : cls u = 1) :
    u.HomotopicRel (unit _ D) {A.pt} := by
  let a : Axis A.carrier A :=
    ⟨ContinuousMap.id _,⟨Prod.snd,continuous_snd⟩,fun _ => rfl,fun _ _ => rfl⟩
  let e := a.face c
  have he : e.Stable {A.pt} ∧ ∀ x, e.erase x ∈ ({A.pt} : Set A.carrier) := by
    refine ⟨⟨?_,fun _ _ => rfl⟩,fun _ => rfl⟩
    rintro x hx t
    change x = A.pt at hx
    exact (c.fixed x hx t).trans hx
  refine Face.rel_of_cls [e] _ ?_ ?_ ?_ (fun _ _ => rfl) h
  · intro l hl
    rw [List.mem_singleton.mp hl]
    exact he
  · intro f x hx
    exact a.at_point c f x hx
  · intro x hx
    exact (congrArg u (show x = A.pt from hx)).trans p

abbrev Domain := (CubeMap.sphere I101).carrier

def family (g : Rep (Fin 102) D) : LoopFam Domain D :=
  (CubeMap.descend (adjoint g)).f

theorem family_null (g : Rep (Fin 102) D) (e : cls (family g) = 1) : cl g = 1 := by
  let c := Collar.sphere (universal (N := I101)) (AS.universal_good _)
  obtain ⟨H⟩ := point_rel c (family g) (CubeMap.descend (adjoint g)).base e
  apply adjoint_injective D
  rw [map_one,adjointHom_cl]
  apply Quotient.sound
  change GenLoop.Homotopic (adjoint g) GenLoop.const
  refine ⟨{ toFun := fun p => H (p.1,universal p.2)
            continuous_toFun := by fun_prop
            map_zero_left := fun y => H.apply_zero (universal y)
            map_one_left := fun y => H.apply_one (universal y)
            prop' := fun t y hy => H.eq_fst t (show universal y ∈ {(CubeMap.sphere I101).pt}
              from universal.property y hy) }⟩

private theorem update (t u : I) (y : I101 → I) :
    Function.update (Cube.insertAt (0 : Fin 102) (t,y)) 0 u =
      Cube.insertAt 0 (u,y) := by
  funext i
  by_cases h : i = 0
  · subst i; simp
  · simp [Homeomorph.funSplitAt_symm_apply,h]

theorem family_double (g : Rep (Fin 102) D) :
    family (GenLoop.transAt 0 g g) = mul (family g) (family g) := by
  apply ContinuousMap.ext
  intro x
  refine Quot.inductionOn x ?_
  intro y
  apply Path.ext
  funext t
  change (adjoint (GenLoop.transAt 0 g g) y : Path D.pt D.pt) t =
    ((adjoint g y : Path D.pt D.pt).trans (adjoint g y)) t
  rw [adjoint_apply,Path.trans_apply]
  have h : Cube.insertAt (0 : Fin 102) (t,y) 0 = t := by simp
  simp only [GenLoop.transAt,GenLoop.coe_copy,h,update]
  split
  · have h₀ : 2*t.val ∈ Set.Icc (0:ℝ) 1 := by constructor <;> linarith [t.property.1]
    rw [Set.projIcc_of_mem zero_le_one h₀]
    rfl
  · have h₁ : 2*t.val-1 ∈ Set.Icc (0:ℝ) 1 := by constructor <;> linarith [t.property.2]
    rw [Set.projIcc_of_mem zero_le_one h₁]
    rfl

theorem family_pow (g : Rep (Fin 102) D) (k : ℕ) :
    cls (family (repeatDouble 0 k g)) = cls (family g) ^ (2^k) := by
  induction k with
  | zero => simp [repeatDouble]
  | succ k ih =>
    rw [repeatDouble,family_double,cls_mul,ih,pow_succ,pow_mul,pow_two]

theorem from_families (k : ℕ) (h : ∀ f : LoopFam Domain D, cls f ^ (2^k) = 1)
    (x : HomotopyGroup.Pi 102 D.carrier D.pt) : x ^ (2^k) = 1 := by
  refine Quotient.inductionOn x ?_
  intro g
  change cl g ^ (2^k) = 1
  rw [← cl_repeat 0]
  exact family_null _ ((family_pow g k).trans (h (family g)))

end Barratt.Height
