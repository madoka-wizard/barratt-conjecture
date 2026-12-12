import Barratt.Sphere.ActualSphere

/-! The mixed representative admits a specified relative contraction
after the Moore pinch. Therefore every comparison sphere, independently
of the chosen filling, lies in the kernel of the pinch. -/
noncomputable section
namespace Barratt.Actual
open Slot Samelson FourFaces LoopFam
open scoped unitInterval
attribute [local instance] A_compact A_t2 Y_compact Y_t2

theorem stationary (a : A.carrier) : (loopMap pinch).f (incLetter.f a) = (loops Q).pt := by
  apply Path.ext
  exact funext fun t => pinch_inclusion ((u.f a : Path SigmaA.pt SigmaA.pt) t)

private theorem zero_letter (z : Axis (P Y) A) :
    push pinch (letter incLetter z) = unit (P Y) Q :=
  ContinuousMap.ext fun x => stationary (z.get x)

theorem raw_contraction : (push pinch rawMixed).HomotopicRel (unit (P Y) Q)
    (Set.range FourFaces.insert) := by
  unfold rawMixed LoopSamelson.mixedWord
  rw [push_left,zero_letter,zero_letter,zero_letter]
  apply comm_unit_rel
  rintro _ ⟨x,rfl⟩
  apply comm_base _ rfl
  apply comm_base _ rfl
  change (loopMap pinch).f (v.f (inc.f x.1)) = _
  rw [letter_inc]
  exact stationary _

theorem normalize_unit {D E : Based} (c : PointCollar D) :
    normalize c (unit (P D) E) = unit (P D) E := by
  apply ContinuousMap.ext
  intro x
  exact Face.seq_base (faces c) Set.univ (fun _ _ => ⟨by simp,by simp⟩)
    (unit (P D) E) (fun _ _ => rfl) x trivial

/-- The descended contraction is fixed on the entire attaching subspace. -/
theorem contraction :
    ((loopMap pinch).f.comp L'.f).HomotopicRel (unit Phi.Mixed.carrier Q)
      (Set.range Phi.attach.f) := by
  obtain ⟨H⟩ := raw_contraction
  let k := H.toContinuousMap.curry
  let F : C(I,LoopFam (P Y) Q) :=
    ⟨fun t => normalize Collar.mixed (k t),
      (Face.seq_continuous (faces Collar.mixed)).comp k.continuous⟩
  have hw (t : I) (p : P Y) (hp : Balanced.wedge p) :
      F.uncurry (t,p) = (loops Q).pt := on_wedge Collar.mixed (k t) p hp
  let G := FourQuot.param (D := Y) (E := loops Q) F.uncurry hw
  have eval (t : I) (p : P Y) : G (t,π₄ Y p) = normalize Collar.mixed (k t) p :=
    FourQuot.param_pack (D := Y) (E := loops Q) F.uncurry hw t p
  have zero (z : Phi.Mixed.carrier) : G (0,z) = (loopMap pinch).f (L'.f z) := by
    obtain ⟨p,hp⟩ := Balanced.pack_surjective Y A A A z
    have e : k 0 = push pinch rawMixed := ContinuousMap.ext H.apply_zero
    change π₄ Y p = z at hp
    rw [← hp,eval,e,normalize_push,mixed_pack]
    rfl
  have fixed (t : I) (z : Phi.Four.carrier) : G (t,Phi.attach.f z) = (loops Q).pt := by
    obtain ⟨p,hp⟩ := Balanced.pack_surjective A A A A z
    change π₄ A p = z at hp
    rw [← hp,attach_pack,eval]
    have e : (k t).comp FourFaces.insert = unit (P A) Q := by
      apply ContinuousMap.ext
      intro x
      exact (H.eq_fst t (show FourFaces.insert x ∈ Set.range FourFaces.insert from
        ⟨x,rfl⟩)).trans (H.fst_eq_snd ⟨x,rfl⟩)
    have h := normalize_insert (k t)
    rw [e,normalize_unit] at h
    exact DFunLike.congr_fun h p
  refine ⟨{ toFun := G,continuous_toFun := G.continuous
            map_zero_left := zero, map_one_left := ?_, prop' := ?_ }⟩
  · intro z
    obtain ⟨p,hp⟩ := Balanced.pack_surjective Y A A A z
    have e : k 1 = unit (P Y) Q := ContinuousMap.ext H.apply_one
    change π₄ Y p = z at hp
    rw [← hp,eval,e,normalize_unit]
    rfl
  · rintro t _ ⟨z,rfl⟩
    exact (fixed t z).trans ((fixed 0 z).symm.trans (zero _))

def lift : construction.FiberLift := by
  let H := Classical.choice contraction
  exact Glue.lift br L L' rfl agree H.toContinuousMap H.apply_zero H.apply_one
    (fun s z => (H.eq_fst s (show Phi.attach.f z ∈ Set.range Phi.attach.f from
       ⟨z,rfl⟩)).trans (H.fst_eq_snd ⟨z,rfl⟩))

theorem in_kernel (l : construction.Filling) : pinchStar (construction.x l) = 1 :=
  pinchStar_x lift l

theorem projected : pinchStar x = 1 := in_kernel filling

end Barratt.Actual
