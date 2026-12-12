import Barratt.Topology.Identity
import Mathlib.Tactic.Group
import Mathlib.Topology.Homotopy.Equiv
import Barratt.Height.Left
import Barratt.Sphere.MeridianLift

/-! Comparing paths with a common source. We multiply in traversal
order. We retain the endpoint equality explicitly, so comparisons
can be applied to pointwise commuting maps. -/
noncomputable section
namespace Barratt.Fold

open MulOpposite Path.Homotopic.Quotient
open scoped unitInterval

variable {V W : Type} [TopologicalSpace V] [TopologicalSpace W]
    {a b c d u : V}

abbrev Aut (x : V) := (FundamentalGroup V x)ᵐᵒᵖ

def cl (p : Path a a) : Aut a := op (FundamentalGroup.fromPath (mk p))

theorem cl_eq {p q : Path a a} : cl p = cl q ↔ p.Homotopic q :=
  ⟨fun h => eq.mp (congrArg unop h),fun h => congrArg
    (fun z => op (FundamentalGroup.fromPath z)) (eq.mpr h)⟩

@[simp] theorem cl_trans (p q : Path a a) : cl (p.trans q) = cl p * cl q := rfl
@[simp] theorem cl_symm (p : Path a a) : cl p.symm = (cl p)⁻¹ := rfl
@[simp] theorem cl_refl (a : V) : cl (Path.refl a) = 1 := rfl

def delta (p : Path a b) (q : Path a c) (e : b = c) : Aut a :=
  cl (p.trans (q.symm.cast e rfl))

theorem delta_congr {p p' : Path a b} {q q' : Path a c} (e : b = c)
    (h : p.Homotopic p') (k : q.Homotopic q') : delta p q e = delta p' q' e := by
  subst c
  exact cl_eq.mpr (h.hcomp k.symm₂)

theorem delta_of_loop (p q : Path a a) : delta p q rfl = cl p * (cl q)⁻¹ := rfl

theorem delta_rev (p : Path a b) (q : Path a c) (e : b = c) :
    delta q p e.symm = (delta p q e)⁻¹ := by
  subst c
  change cl (q.trans p.symm) = cl (p.trans q.symm).symm
  rw [Path.trans_symm,Path.symm_symm]

theorem delta_one (p : Path a b) (q : Path a c) (e : b = c) :
    delta p q e = 1 ↔ p.Homotopic (q.cast rfl e) := by
  subst c
  apply Iff.trans (unop_injective.eq_iff (a := delta p q rfl) (b := 1)).symm
  change (mk p).trans (mk q).symm = Path.Homotopic.Quotient.refl a ↔ p.Homotopic q
  rw [← eq]
  constructor
  · intro h
    have H := congrArg (fun z : Path.Homotopic.Quotient a a => z.trans (mk q)) h
    simp only [trans_assoc,symm_trans,trans_refl,refl_trans] at H
    exact H
  · intro h
    rw [h,trans_symm]

theorem delta_chain (p : Path a b) (q : Path a c) (r : Path a d) (e : b = c) (f : c = d) :
    delta p q e * delta q r f = delta p r (e.trans f) := by
  subst c
  subst d
  apply unop_injective
  change ((mk p).trans (mk q).symm).trans ((mk q).trans (mk r).symm) =
    (mk p).trans (mk r).symm
  rw [trans_assoc,← trans_assoc (mk q).symm,symm_trans,refl_trans]

theorem delta_tail (p : Path a b) (q : Path a c) (r : Path b d) (s : Path c u)
    (e : b = c) (f : d = u) (h : ∀ t, r t = s t) :
    delta (p.trans r) (q.trans s) f = delta p q e := by
  subst c
  subst u
  have E : r = s := Path.ext (funext h)
  subst s
  change cl ((p.trans r).trans (q.trans r).symm) = cl (p.trans q.symm)
  rw [Path.trans_symm]
  apply unop_injective
  change ((mk p).trans (mk r)).trans ((mk r).symm.trans (mk q).symm) =
    (mk p).trans (mk q).symm
  rw [trans_assoc,← trans_assoc (mk r),trans_symm,refl_trans]

theorem delta_head (p q : Path a a) (r : Path a b) (s : Path a c) (e : b = c) :
    delta (p.trans r) (q.trans s) e = cl p * delta r s e * (cl q)⁻¹ := by
  subst c
  change cl ((p.trans r).trans (q.trans s).symm) = cl p * cl (r.trans s.symm) * (cl q)⁻¹
  rw [Path.trans_symm]
  apply unop_injective
  change ((mk p).trans (mk r)).trans ((mk s).symm.trans (mk q).symm) =
    ((mk p).trans ((mk r).trans (mk s).symm)).trans (mk q).symm
  simp only [trans_assoc]

def along (f : C(V,W)) (a : V) : Aut a →* Aut (f a) := (FundamentalGroup.map f a).op

theorem along_cl (f : C(V,W)) (p : Path a a) :
    along f a (cl p) = cl (p.map f.continuous) := rfl

theorem along_delta (f : C(V,W)) (p : Path a b) (q : Path a c) (e : b = c) :
    along f a (delta p q e) = delta (p.map f.continuous) (q.map f.continuous) (congrArg f e) := by
  subst c
  change cl ((p.trans q.symm).map f.continuous) =
    cl ((p.map f.continuous).trans (q.map f.continuous).symm)
  apply congrArg cl
  apply Path.ext
  funext t
  change f ((p.trans q.symm) t) = ((p.map f.continuous).trans (q.map f.continuous).symm) t
  rw [Path.trans_apply,Path.trans_apply]
  split <;> rfl

end Barratt.Fold

end

/-! Two factorizations of a diagonal path and the interchange law. -/
noncomputable section
namespace Barratt.Fold

open scoped unitInterval

variable {V W U : Type} [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace U]
    {a b : V} {c d : W}

theorem prod_hom {p p' : Path a b} {q q' : Path c d} (h : p.Homotopic p') (k : q.Homotopic q') :
    (p.prod q).Homotopic (p'.prod q') := by
  obtain ⟨H⟩ := h
  obtain ⟨K⟩ := k
  exact ⟨{ toFun := fun z => (H z,K z)
           continuous_toFun := by fun_prop
           map_zero_left := fun t => Prod.ext (H.apply_zero t) (K.apply_zero t)
           map_one_left := fun t => Prod.ext (H.apply_one t) (K.apply_one t)
           prop' := fun t s hs => Prod.ext (H.eq_fst t hs) (K.eq_fst t hs) }⟩

def row (m : C(V × W,U)) (x : V) : C(W,U) := ⟨fun y => m (x,y),by fun_prop⟩
def col (m : C(V × W,U)) (y : W) : C(V,U) := ⟨fun x => m (x,y),by fun_prop⟩

def diag (m : C(V × W,U)) (p : Path a b) (q : Path c d) : Path (m (a,c)) (m (b,d)) :=
  (p.prod q).map m.continuous

theorem first (m : C(V × W,U)) (p : Path a b) (q : Path c d) :
    (diag m p q).Homotopic
      ((p.map (col m c).continuous).trans (q.map (row m b).continuous)) := by
  have H := prod_hom (Path.Homotopic.trans_refl p).symm (Path.Homotopic.refl_trans q).symm
  rw [← Path.trans_prod_eq_prod_trans] at H
  have E := H.map m
  rw [Path.map_trans] at E
  exact E

theorem second (m : C(V × W,U)) (p : Path a b) (q : Path c d) :
    (diag m p q).Homotopic
      ((q.map (row m a).continuous).trans (p.map (col m d).continuous)) := by
  have H := prod_hom (Path.Homotopic.refl_trans p).symm (Path.Homotopic.trans_refl q).symm
  rw [← Path.trans_prod_eq_prod_trans] at H
  have E := H.map m
  rw [Path.map_trans] at E
  exact E

theorem interchange (m : C(V × W,U)) (p : Path a a) (q : Path c c) :
    Commute (cl (p.map (col m c).continuous)) (cl (q.map (row m a).continuous)) :=
  cl_eq.mpr ((first m p q).symm.trans (second m p q))

end Barratt.Fold

end

/-! Left and right translations of the space of loops at any loop
are homotopy equivalences. The reparametrizations are uniform in
the moving loop. -/
noncomputable section
namespace Barratt.Fold

open Path.Homotopy
open scoped unitInterval

variable {V : Type} [TopologicalSpace V] {a : V}

abbrev Loops (a : V) := Path a a

theorem reparam_family {T : Type} [TopologicalSpace T] (f g : C(T,Loops a))
    (u : I → I) (hu : Continuous u) (h₀ : u 0 = 0) (h₁ : u 1 = 1)
    (e : ∀ x, g x = (f x).reparam u hu h₀ h₁) : f.Homotopic g := by
  let k : I × T → Loops a := fun z =>
    (f z.2).reparam (fun t => Set.Icc.convexComb t (u t) z.1)
      (by fun_prop) (by simp [h₀]) (by simp [h₁])
  have hk : Continuous k := by
    apply Path.continuous_uncurry_iff.mp
    change Continuous fun z : (I × T) × I =>
      f z.1.2 (Set.Icc.convexComb z.2 (u z.2) z.1.1)
    fun_prop
  refine ⟨{ toFun := k, continuous_toFun := hk, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro x
    apply Path.ext
    funext t
    change f x (Set.Icc.convexComb t (u t) 0) = f x t
    rw [Set.Icc.convexComb_zero]
  · intro x
    rw [e]
    apply Path.ext
    funext t
    change f x (Set.Icc.convexComb t (u t) 1) = f x (u t)
    rw [Set.Icc.convexComb_one]

def right (p : Loops a) : C(Loops a,Loops a) := ⟨fun q => q.trans p,by fun_prop⟩

theorem right_unit : (right (Path.refl a)).Homotopic (ContinuousMap.id _) :=
  (reparam_family (ContinuousMap.id _) (right (Path.refl a))
    (fun t => ⟨transReflReparamAux t,transReflReparamAux_mem_I t⟩) (by fun_prop)
    (Subtype.ext transReflReparamAux_zero) (Subtype.ext transReflReparamAux_one)
    (fun p => trans_refl_reparam p)).symm

theorem right_assoc (p q : Loops a) :
    ((right q).comp (right p)).Homotopic (right (p.trans q)) :=
  (reparam_family (right (p.trans q)) ((right q).comp (right p))
    (fun t => ⟨transAssocReparamAux t,transAssocReparamAux_mem_I t⟩) (by fun_prop)
    (Subtype.ext transAssocReparamAux_zero) (Subtype.ext transAssocReparamAux_one)
    (fun r => trans_assoc_reparam r p q)).symm

theorem right_hom {p q : Loops a} (h : p.Homotopic q) : (right p).Homotopic (right q) := by
  obtain ⟨H⟩ := h
  let u : C(I,Loops a) := ⟨fun s =>
    { toFun := fun t => H (s,t)
      continuous_toFun := by fun_prop
      source' := H.source s
      target' := H.target s },by
    apply Path.continuous_uncurry_iff.mp
    exact H.continuous⟩
  have E : u 0 = p := Path.ext (funext H.apply_zero)
  have F : u 1 = q := Path.ext (funext H.apply_one)
  exact ⟨{ toFun := fun z => z.2.trans (u z.1)
           continuous_toFun := by fun_prop
           map_zero_left := fun x => congrArg x.trans E
           map_one_left := fun x => congrArg x.trans F }⟩

def rightEquiv (p : Loops a) : ContinuousMap.HomotopyEquiv (Loops a) (Loops a) where
  toFun := right p
  invFun := right p.symm
  left_inv := (right_assoc _ _).trans ((right_hom (Path.Homotopic.trans_symm p)).trans right_unit)
  right_inv := (right_assoc _ _).trans ((right_hom (Path.Homotopic.symm_trans p)).trans right_unit)

def reverse (a : V) : ContinuousMap.HomotopyEquiv (Loops a) (Loops a) where
  toFun := ⟨Path.symm,Path.continuous_symm⟩
  invFun := ⟨Path.symm,Path.continuous_symm⟩
  left_inv := by
    convert ContinuousMap.Homotopic.refl (ContinuousMap.id (Loops a)) using 1
    exact ContinuousMap.ext Path.symm_symm
  right_inv := by
    convert ContinuousMap.Homotopic.refl (ContinuousMap.id (Loops a)) using 1
    exact ContinuousMap.ext Path.symm_symm

def leftEquiv (p : Loops a) : ContinuousMap.HomotopyEquiv (Loops a) (Loops a) :=
  ((reverse a).trans (rightEquiv p.symm)).trans (reverse a)

theorem leftEquiv_apply (p q : Loops a) : leftEquiv p q = p.trans q := by
  change (q.symm.trans p.symm).symm = _
  rw [Path.trans_symm,Path.symm_symm,Path.symm_symm]

end Barratt.Fold

end

/-! The fundamental group of a loop space at an arbitrary loop is
abelian. Translation identifies the two images at the doubled loop
with its full fundamental group. -/
noncomputable section
namespace Barratt.Fold

open CategoryTheory
open scoped unitInterval

variable {V W : Type} [TopologicalSpace V] [TopologicalSpace W] {a b : V}

theorem ht_inj (e : ContinuousMap.HomotopyEquiv V W) {p q : Path a b}
    (h : (p.map e.continuous).Homotopic (q.map e.continuous)) : p.Homotopic q := by
  let F := (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).functor
  apply Path.Homotopic.Quotient.eq.mp
  apply F.map_injective (X := FundamentalGroupoid.mk a) (Y := FundamentalGroupoid.mk b)
  exact Path.Homotopic.Quotient.eq.mpr h

def Central (a : V) := ∀ p q : Path a a, Commute (cl p) (cl q)

theorem Central.down (e : ContinuousMap.HomotopyEquiv V W) (h : Central (e a)) :
    Central a := by
  intro p q
  apply (cl_eq (p := p.trans q) (q := q.trans p)).mpr
  apply ht_inj e
  rw [Path.map_trans,Path.map_trans]
  exact cl_eq.mp (h (p.map e.continuous) (q.map e.continuous))

def join (a : V) : C(Loops a × Loops a,Loops a) :=
  ⟨fun z => z.1.trans z.2,by fun_prop⟩

theorem doubled (p : Loops a) : Central (p.trans p) := by
  let e := leftEquiv p
  have E : e.toFun = row (join a) p := ContinuousMap.ext fun q => leftEquiv_apply p q
  let e' : ContinuousMap.HomotopyEquiv (Loops a) (Loops a) :=
    { toFun := row (join a) p
      invFun := e.invFun
      left_inv := by rw [← E]; exact e.left_inv
      right_inv := by rw [← E]; exact e.right_inv }
  intro u v
  obtain ⟨x,hx⟩ := Height.path_onto (rightEquiv p) (x := p) (y := p) u
  obtain ⟨y,hy⟩ := Height.path_onto e' (x := p) (y := p) v
  have h₁ : cl (x.map (col (join a) p).continuous) = cl u := cl_eq.mpr hx
  have h₂ : cl (y.map (row (join a) p).continuous) = cl v := cl_eq.mpr hy
  rw [← h₁,← h₂]
  exact interchange (join a) x y

theorem loops_central (p : Loops a) : Central p :=
  Central.down (rightEquiv p) (doubled p)

theorem retract_central (i : C(V,W)) (r : C(W,V)) (e : ∀ z, r (i z) = z)
    (h : Central (i a)) : Central a := by
  intro p q
  let f := r.comp i
  have he : f = ContinuousMap.id V := ContinuousMap.ext e
  have hh : (p.trans q).Homotopic (q.trans p) := by
    have H : ((p.trans q).map i.continuous).Homotopic ((q.trans p).map i.continuous) := by
      rw [Path.map_trans,Path.map_trans]
      exact cl_eq.mp (h _ _)
    have R : ((p.trans q).map f.continuous).Homotopic ((q.trans p).map f.continuous) := H.map r
    rw [he] at R
    exact R
  exact cl_eq.mpr hh

end Barratt.Fold

end

/-! The fundamental group of a pointed mapping space whose source
is a suspension is abelian at every map. The retraction is the usual
loop-suspension adjunction on actual mapping spaces. -/
noncomputable section
namespace Barratt.Fold

open scoped unitInterval

abbrev Hom (A B : Based) := (pointedMaps A B).carrier
abbrev End (A : Based) := Hom A A

variable {A B : Based}

@[ext] theorem hom_ext {u v : Hom A B} (h : ∀ x, u.val x = v.val x) :
    u = v := Subtype.ext (ContinuousMap.ext h)

def op (A : Based) [LocallyCompactSpace A.carrier] : C(End A × End A,End A) :=
  ⟨fun z => ⟨z.1.val.comp z.2.val,by rw [ContinuousMap.comp_apply,z.2.property,z.1.property]⟩,
    by
      apply Continuous.subtype_mk
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun z : (End A × End A) × A.carrier =>
        z.1.1.val (z.1.2.val z.2))
      fun_prop⟩

abbrev product [LocallyCompactSpace A.carrier] (x y : End A) : End A := op A (x,y)

def encode (A B : Based) [CompactSpace A.carrier] [T2Space A.carrier] :
    C(Hom A.sus B,Loops (pointedMaps A B).pt) :=
  ⟨fun u =>
    { toFun := fun t => ⟨(u.val.comp A.meridian).curry t,
        (congrArg u.val (A.meridian_base _ _ (.inr (.inr rfl)))).trans u.property⟩
      continuous_toFun := (u.val.comp A.meridian).curry.continuous.subtype_mk _
      source' := hom_ext fun _ => (congrArg u.val (A.meridian_base _ _ (.inl rfl))).trans u.property
      target' := hom_ext fun _ => (congrArg u.val (A.meridian_base _ _ (.inr (.inl rfl)))).trans
        u.property },by
    apply Path.continuous_uncurry_iff.mp
    apply Continuous.subtype_mk
    change Continuous fun z : Hom A.sus B × I => (z.1.val.comp A.meridian).curry z.2
    letI := A.sus_compact
    letI := A.sus_t2
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous fun z : (Hom A.sus B × I) × A.carrier =>
      z.1.1.val (A.meridian (z.1.2,z.2))
    fun_prop⟩

variable [CompactSpace A.carrier] [T2Space A.carrier]

def unc (p : Loops (pointedMaps A B).pt) : C(I × A.carrier,B.carrier) :=
  ⟨fun z => (p z.1).val z.2,by fun_prop⟩

theorem unc_base (p : Loops (pointedMaps A B).pt) (z : I × A.carrier)
    (h : z.1 = 0 ∨ z.1 = 1 ∨ z.2 = A.pt) : unc p z = B.pt := by
  change (p z.1).val z.2 = _
  rcases h with h|h|h
  · rw [h,p.source]; rfl
  · rw [h,p.target]; rfl
  · rw [h]; exact (p _).property

def unpack (p : Loops (pointedMaps A B).pt) : Hom A.sus B :=
  ⟨⟨Quot.lift (unc p) (fun x y h => (unc_base p x h.1).trans (unc_base p y h.2).symm),
    continuous_quot_lift _ (unc p).continuous⟩,unc_base p (0,A.pt) (.inl rfl)⟩

def decode (A B : Based) [CompactSpace A.carrier] [T2Space A.carrier] :
    C(Loops (pointedMaps A B).pt,Hom A.sus B) :=
  ⟨unpack,by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    let f : C(Loops (pointedMaps A B).pt × A.sus.carrier,A.sus.carrier) := ⟨Prod.snd,continuous_snd⟩
    change Continuous fun z : Loops (pointedMaps A B).pt × A.sus.carrier => (unpack z.1).val z.2
    apply Meridian.continuous (A := A) f
    let S := Meridian.graph (A := A) f
    have e (z : S) : (unpack z.val.1.1).val z.val.1.2 =
        (z.val.1.1 z.val.2.1).val z.val.2.2 := by
      change (unpack z.val.1.1).val (f z.val.1) = _
      rw [z.property]
      rfl
    exact (show Continuous (fun z : S => (z.val.1.1 z.val.2.1).val z.val.2.2) by
      fun_prop).congr fun z => (e z).symm⟩

theorem encode_id (u : Hom A.sus B) : decode A B (encode A B u) = u := by
  apply hom_ext
  intro x
  exact Quot.inductionOn x (fun _ => rfl)

theorem central (u : Hom A.sus B) : Central u :=
  retract_central (encode A B) (decode A B) encode_id (loops_central _)

end Barratt.Fold

end
