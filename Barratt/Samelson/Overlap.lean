import Barratt.Topology.Smash
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic.FinCases

/-!
# Commuting terms with a shared suspended input

Move the two copies of the input in opposite directions along their
common meridian. At the end at least one copy is the base point.
Consequently one term is the identity and the two products agree.
Reverse the deformation with the factors interchanged.
-/

noncomputable section
namespace Barratt.Overlap

open scoped unitInterval

def slide (left : Bool) : C(I × I,I) where
  toFun p := Set.projIcc 0 1 zero_le_one
    (if left then (p.1 : ℝ) + (p.2 : ℝ) * (p.1 : ℝ)
     else (p.1 : ℝ) - (p.2 : ℝ) * (1 - (p.1 : ℝ)))
  continuous_toFun := by cases left <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop

theorem slide_start (left : Bool) (t : I) : slide left (t,0) = t := by
  cases left <;> simp [slide, Set.projIcc_of_mem zero_le_one t.property]

theorem slide_zero (left : Bool) (s : I) : slide left (0,s) = 0 := by
  cases left
  · simp only [slide, ContinuousMap.coe_mk, Bool.false_eq_true, if_false,
      show ((0 : I) : ℝ) = 0 from rfl]
    exact Set.projIcc_of_le_left zero_le_one (by linarith [s.property.1])
  · simp [slide]

theorem slide_one (left : Bool) (s : I) : slide left (1,s) = 1 := by
  cases left
  · simp [slide]
  · simp only [slide, ContinuousMap.coe_mk, if_true, show ((1 : I) : ℝ) = 1 from rfl]
    exact Set.projIcc_of_right_le zero_le_one (by linarith [s.property.1])

theorem separate (t : I) :
    slide true (t,1) = 1 ∨ slide false (t,1) = 0 := by
  simp only [slide, ContinuousMap.coe_mk, Bool.false_eq_true, if_true, if_false,
    show ((1 : I) : ℝ) = 1 from rfl]
  rcases le_total (1/2 : ℝ) (t : ℝ) with h | h
  · exact .inl (Set.projIcc_of_right_le zero_le_one (by linarith))
  · exact .inr (Set.projIcc_of_le_left zero_le_one (by linarith))

private def raw (A : Based) (left : Bool) : C((I × A.carrier) × I,A.sus.carrier) :=
  ⟨fun p => A.meridian (slide left (p.1.1,p.2),p.1.2), by fun_prop⟩

private theorem side (A : Based) (left : Bool) (p : I × A.carrier)
    (h : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = A.pt) (s : I) :
    (raw A left).curry p s = A.sus.pt := by
  apply A.meridian_base
  rcases h with h | h | h
  · exact .inl (by rw [h, slide_zero])
  · exact .inr (.inl (by rw [h, slide_one]))
  · exact .inr (.inr h)

/-- The two homotopies defined on the actual reduced suspension. -/
def move (A : Based) (left : Bool) : C(A.sus.carrier,C(I,A.sus.carrier)) :=
  ⟨Quot.lift (raw A left).curry (by
     intro p q h
     exact ContinuousMap.ext fun s => (side A left p h.1 s).trans (side A left q h.2 s).symm),
   continuous_quot_lift _ (raw A left).curry.continuous⟩

theorem move_start (A : Based) (left : Bool) (x : A.sus.carrier) : move A left x 0 = x := by
  refine Quot.inductionOn x ?_
  rintro ⟨t,a⟩
  change A.meridian (slide left (t,0),a) = A.meridian (t,a)
  rw [slide_start]

theorem move_end (A : Based) (x : A.sus.carrier) :
    move A true x 1 = A.sus.pt ∨ move A false x 1 = A.sus.pt := by
  refine Quot.inductionOn x ?_
  rintro ⟨t,a⟩
  rcases separate t with hl | hr
  · exact .inl (A.meridian_base _ _ (.inr (.inl hl)))
  · exact .inr (A.meridian_base _ _ (.inl hr))

variable {A : Based} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {T : Type} [TopologicalSpace T]

theorem commute (u v : C(T,G)) (r : C(T,A.sus.carrier))
    (U V : C(T × A.sus.carrier,G))
    (hu : ∀ t, U (t,r t) = u t) (hv : ∀ t, V (t,r t) = v t)
    (bu : ∀ t, U (t,A.sus.pt) = 1) (bv : ∀ t, V (t,A.sus.pt) = 1) :
    ContinuousMap.Homotopic (u * v) (v * u) := by
  let a : C(I × T,G) := ⟨fun p => U (p.2,move A true (r p.2) p.1), by fun_prop⟩
  let b : C(I × T,G) := ⟨fun p => V (p.2,move A false (r p.2) p.1), by fun_prop⟩
  let w : C(T,G) := ⟨fun t => a (1,t) * b (1,t), by fun_prop⟩
  have ha (t : T) : a (0,t) = u t := by simp [a, move_start, hu]
  have hb (t : T) : b (0,t) = v t := by simp [b, move_start, hv]
  have hend (t : T) : b (1,t) * a (1,t) = w t := by
    rcases move_end A (r t) with h | h
    · have h₁ : a (1,t) = 1 := by simp [a,h,bu]
      simp [w,h₁]
    · have h₂ : b (1,t) = 1 := by simp [b,h,bv]
      simp [w,h₂]
  have f : ContinuousMap.Homotopic (u * v) w :=
    ⟨{ toFun := fun p => a p * b p
       continuous_toFun := by fun_prop
       map_zero_left := fun t => by rw [ha,hb]; rfl
       map_one_left := fun _ => rfl }⟩
  have g : ContinuousMap.Homotopic (v * u) w :=
    ⟨{ toFun := fun p => b p * a p
       continuous_toFun := by fun_prop
       map_zero_left := fun t => by rw [ha,hb]; rfl
       map_one_left := hend }⟩
  exact f.trans g.symm

abbrev Four (B : Type) := B × B × B × B

def coord {B : Type} (i : Fin 4) (x : Four B) : B :=
  match i with
  | 0 => x.1
  | 1 => x.2.1
  | 2 => x.2.2.1
  | 3 => x.2.2.2

private def replace {B : Type} (i : Fin 4) (x : Four B) (z : B) : Four B :=
  match i with
  | 0 => (z,x.2.1,x.2.2.1,x.2.2.2)
  | 1 => (x.1,z,x.2.2.1,x.2.2.2)
  | 2 => (x.1,x.2.1,z,x.2.2.2)
  | 3 => (x.1,x.2.1,x.2.2.1,z)

theorem commute_prod (u v : C(Four A.sus.carrier,G)) (i : Fin 4)
    (hu : ∀ x, coord i x = A.sus.pt → u x = 1)
    (hv : ∀ x, coord i x = A.sus.pt → v x = 1) :
    ContinuousMap.Homotopic (u * v) (v * u) := by
  let r : C(Four A.sus.carrier,A.sus.carrier) := ⟨coord i, by
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd.fst
    · exact continuous_snd.snd.fst
    · exact continuous_snd.snd.snd⟩
  let changeAt : C(Four A.sus.carrier × A.sus.carrier,Four A.sus.carrier) :=
    ⟨fun p => replace i p.1 p.2, by
      fin_cases i <;> simp [replace] <;> exact ⟨by fun_prop,by fun_prop,by fun_prop,by fun_prop⟩⟩
  have same (x : Four A.sus.carrier) : changeAt (x,r x) = x := by
    simp only [changeAt, r, ContinuousMap.coe_mk]
    fin_cases i <;> rfl
  have base (x : Four A.sus.carrier) : coord i (changeAt (x,A.sus.pt)) = A.sus.pt := by
    simp only [changeAt, ContinuousMap.coe_mk]
    fin_cases i <;> rfl
  exact commute u v r (u.comp changeAt) (v.comp changeAt)
    (fun x => congrArg u (same x)) (fun x => congrArg v (same x))
    (fun x => hu _ (base x)) (fun x => hv _ (base x))

end Barratt.Overlap
