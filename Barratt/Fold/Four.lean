import Barratt.Fold.Outer

/-! A nullhomotopy of the fourth multiple of the identity on X
in the actual based mapping space, without stable input. -/
noncomputable section
namespace Barratt.Fold

open scoped unitInterval
attribute [local instance] Y_t2 Y_compact

theorem encoded_joined {f g : End X} (h : Joined f g) :
    (encode Y X f).Homotopic (encode Y X g) := by
  obtain ⟨p⟩ := h
  let L : C(I,Loops (pointedMaps Y X).pt) := (encode Y X).comp p.toContinuousMap
  have E₀ : L 0 = encode Y X f := congrArg (encode Y X) p.source
  have E₁ : L 1 = encode Y X g := congrArg (encode Y X) p.target
  refine ⟨{ toFun := fun z => L z.1 z.2
            continuous_toFun := by fun_prop
            map_zero_left := fun t => congrArg (fun q : Loops (pointedMaps Y X).pt => q t) E₀
            map_one_left := fun t => congrArg (fun q : Loops (pointedMaps Y X).pt => q t) E₁
            prop' := ?_ }⟩
  rintro s t (h|h)
  · change t = 0 at h
    subst t
    exact (L s).source.trans (encode Y X f).source.symm
  · change t = 1 at h
    subst t
    exact (L s).target.trans (encode Y X f).target.symm

theorem four_homotopy : fourLoop.Homotopic (Path.refl (pointedMaps Y X).pt) := by
  have e : encode Y X outerFour = fourLoop := Path.ext (funext fun _ => rfl)
  have f : encode Y X point = Path.refl (pointedMaps Y X).pt := Path.ext (funext fun _ => rfl)
  rw [← e,← f]
  exact encoded_joined outer_null

theorem four : idClass Y ^ 4 = 1 := by
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,pow_two,pow_two]
  exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr four_homotopy)

end Barratt.Fold
