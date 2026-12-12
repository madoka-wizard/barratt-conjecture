import Barratt.Sphere.CellSource

/-!
# The quotient by the lower projective line

After collapsing the lower cell, the unreduced Hopf mapping cone becomes
the unreduced suspension of the attaching sphere. The upper-cell map from
the reduced suspension pulls back to a map based homotopic to this
homeomorphism. The homotopy is obtained by varying the contraction in
the characteristic map.
-/

noncomputable section
namespace Barratt.UpperSphere
open HopfCone Characteristic UpperSlot
open scoped unitInterval

inductive Rel : (I × S7) → (I × S7) → Prop
  | bottom (q r : S7) : Rel (0,q) (0,r)
  | tip (q r : S7) : Rel (1,q) (1,r)

abbrev Space := Quot Rel
def south : Space := Quot.mk Rel (0,base7)

private def raw : C((I × S7) × I,U.carrier) :=
  ⟨fun z => p.f (deform (z.2,z.1)), by fun_prop⟩

private def family : C(Space,C(I,U.carrier)) :=
  ⟨Quot.lift raw.curry (by
     intro x y h
     apply ContinuousMap.ext
     intro s
     change p.f (deform (s,x)) = p.f (deform (s,y))
     cases h with
     | bottom q r => rw [deform_zero, deform_zero, p_lower, p_lower]
     | tip q r => rw [deform_apex s q r]),
   continuous_quot_lift _ raw.curry.continuous⟩

def homotopy : C(I × Space,U.carrier) :=
  ⟨fun z => family z.2 z.1, by fun_prop⟩

theorem homotopy_apply (s t : I) (q : S7) :
    homotopy (s,Quot.mk Rel (t,q)) = p.f (deform (s,t,q)) := rfl

theorem homotopy_south (s : I) : homotopy (s,south) = U.pt := by
  rw [south, homotopy_apply, deform_zero, p_lower]

private def forward : C(Space,U.carrier) := homotopy.curry 1

private def collapseCone : C(HopfCell.Cone,Space) :=
  ⟨Quot.lift (Sum.elim (fun _ : S4 => south) (Quot.mk Rel)) (by
     intro x y h
     cases h with
     | attach q => exact Quot.sound (.bottom q base7)
     | tip q r => exact Quot.sound (.tip q r)),
   continuous_quot_lift _ (continuous_const.sumElim continuous_quot_mk)⟩

private def quotientMap : C(HP2.carrier,Space) :=
  collapseCone.comp ⟨HopfCell.homeo.symm,HopfCell.homeo.symm.continuous⟩

private theorem quotient_lower (z : S4) : quotientMap (lower z) = south := by
  change collapseCone (HopfCell.homeo.symm (lower z)) = south
  rw [← HopfCell.homeo_lower, Homeomorph.symm_apply_apply]
  rfl

private theorem quotient_top (x : I × S7) : quotientMap (top x) = Quot.mk Rel x := by
  change collapseCone (HopfCell.homeo.symm (top x)) = Quot.mk Rel x
  rw [← HopfCell.homeo_top, Homeomorph.symm_apply_apply]
  rfl

private def inverse : C(U.carrier,Space) :=
  ⟨Quot.lift quotientMap (by
     rintro x y ⟨⟨z,rfl⟩,⟨w,rfl⟩⟩
     rw [quotient_lower, quotient_lower]),
   continuous_quot_lift _ quotientMap.continuous⟩

def homeo : Space ≃ₜ U.carrier where
  toFun := forward
  invFun := inverse
  left_inv x := Quot.inductionOn x (fun y => quotient_top y)
  right_inv := by
    intro x
    obtain ⟨y,rfl⟩ := p_surjective x
    obtain ⟨z,rfl⟩ := top_surjective y
    change forward (quotientMap (top z)) = p.f (top z)
    rw [quotient_top]
    rfl
  continuous_toFun := forward.continuous
  continuous_invFun := inverse.continuous

theorem homeo_apply (t : I) (q : S7) :
    homeo (Quot.mk Rel (t,q)) = p.f (top (t,q)) := rfl

theorem homeo_south : homeo south = U.pt := homotopy_south 1

def reduce : C(Space,CellMap.S7.sus.carrier) :=
  ⟨Quot.lift CellMap.S7.meridian (by
     intro x y h
     cases h with
     | bottom q r => exact Quot.sound ⟨.inl rfl,.inl rfl⟩
     | tip q r => exact Quot.sound ⟨.inr (.inl rfl),.inr (.inl rfl)⟩),
   continuous_quot_lift _ CellMap.S7.meridian.continuous⟩

theorem reduce_apply (t : I) (q : S7) :
    reduce (Quot.mk Rel (t,q)) = CellMap.S7.meridian (t,q) := rfl

theorem high_homotopic :
    ContinuousMap.HomotopicRel (CellMap.high.f.comp reduce) ⟨homeo,homeo.continuous⟩ {south} := by
  refine ⟨{ toContinuousMap := homotopy
            map_zero_left := ?_
            map_one_left := fun _ => rfl
            prop' := ?_ }⟩
  · intro x
    refine Quot.inductionOn x ?_
    rintro ⟨t,q⟩
    exact congrArg p.f (deform_start t q)
  · intro s x hx
    have he : x = south := hx
    subst x
    exact (homotopy_south s).trans CellMap.high.base.symm

end Barratt.UpperSphere

end

/-! A based right homotopy inverse for the map of the upper Hopf cell.
In particular its action is split surjective on every cubical homotopy
group. No identification of the homotopy groups of spheres is needed. -/
noncomputable section
namespace Barratt.UpperSphere
open CubeMap UpperSlot

def sectionMap : U.Map CellMap.S7.sus where
  f := ⟨fun x => reduce (homeo.symm x), by fun_prop⟩
  base := by
    change reduce (homeo.symm U.pt) = _
    rw [← homeo_south, homeo.symm_apply_apply]
    rfl

theorem section_rel : ContinuousMap.HomotopicRel
    (CellMap.high.f.comp sectionMap.f) (ContinuousMap.id U.carrier) {U.pt} := by
  obtain ⟨H⟩ := high_homotopic
  refine ⟨{ toFun := fun p => H (p.1,homeo.symm p.2)
            continuous_toFun := by fun_prop
            map_zero_left := fun x => H.apply_zero (homeo.symm x)
            map_one_left := fun x => (H.apply_one (homeo.symm x)).trans (homeo.apply_symm_apply x)
            prop' := ?_ }⟩
  intro t x hx
  have he : x = U.pt := hx
  have hs : homeo.symm x = south := by rw [he,← homeo_south,homeo.symm_apply_apply]
  exact H.eq_fst t (show homeo.symm x ∈ ({south} : Set Space) from hs)

theorem section_induced {N : Type} [DecidableEq N] [Nonempty N]
    (x : HomotopyGroup N U.carrier U.pt) :
    induced N CellMap.high (induced N sectionMap x) = x := by
  obtain ⟨g,rfl⟩ : ∃ g : Rep N U, cl g = x := Quotient.exists_rep x
  obtain ⟨H⟩ := section_rel
  apply Quotient.sound
  change GenLoop.Homotopic (post CellMap.high (post sectionMap g)) g
  refine ⟨{ toFun := fun p => H (p.1,g p.2)
            continuous_toFun := by fun_prop
            map_zero_left := fun y => H.apply_zero _
            map_one_left := fun y => H.apply_one _
            prop' := ?_ }⟩
  exact fun t y hy => H.eq_fst t (show g y ∈ ({U.pt} : Set U.carrier) from g.property y hy)

theorem high_surjective (N : Type) [DecidableEq N] [Nonempty N] :
    Function.Surjective (induced N CellMap.high) :=
  fun x => ⟨induced N sectionMap x,section_induced x⟩

end Barratt.UpperSphere

end
