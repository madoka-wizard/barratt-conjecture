import Barratt.Cellular.Sequence
import Barratt.AS.Axes
import Barratt.Cellular.Radial
import Barratt.Height.Five
import Barratt.Height.Reach
import Barratt.Height.Sphere

/-! Comparing the closed unit disk in the sup norm with the unit cube. -/
noncomputable section
namespace Barratt.Cellular

open scoped unitInterval
open Set

namespace Disk
variable {L : Type} [Fintype L]

def cube (L : Type) [Fintype L] : C(Disk L,L → I) :=
  ⟨fun v i => ⟨(v.val i + 1)/2,by
    obtain ⟨a,b⟩ := abs_le.mp (show |v.val i| ≤ 1 from coord v i)
    exact ⟨by linarith,by linarith⟩⟩,by
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    exact (((continuous_apply i).comp continuous_subtype_val).add continuous_const).div_const _⟩

def ofCube (u : L → I) : Disk L :=
  wrap (fun i => 2 * (u i:ℝ) - 1) (by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(u i).property.1],by linarith [(u i).property.2]⟩)

theorem to_of (u : L → I) : cube L (ofCube u) = u := by
  funext i
  apply Subtype.ext
  change (2*(u i:ℝ)-1+1)/2 = (u i:ℝ)
  ring

theorem of_to (v : Disk L) : ofCube (cube L v) = v := by
  apply Subtype.ext
  funext i
  change 2*((v.val i+1)/2)-1 = v.val i
  ring

theorem inj : Function.Injective (cube L) := Function.LeftInverse.injective of_to

theorem edge (v : Disk L) : cube L v ∈ Cube.boundary L ↔ ‖v.val‖ = 1 := by
  have E : ‖v.val‖ = 1 ↔ ¬ ‖v.val‖ < 1 := by
    constructor
    · exact fun h => h.not_lt
    · exact fun h => le_antisymm (bound v) (not_lt.mp h)
  rw [E,pi_norm_lt_iff zero_lt_one]
  constructor
  · rintro ⟨i,hi⟩ h
    have A := abs_lt.mp (show |v.val i| < 1 from h i)
    rcases hi with a|a
    · have h₀ : (v.val i+1)/2 = 0 := congrArg Subtype.val a
      linarith
    · have h₁ : (v.val i+1)/2 = 1 := congrArg Subtype.val a
      linarith
  · intro h
    obtain ⟨i,hi⟩ := not_forall.mp h
    have hi' := (le_antisymm (coord v i) (not_lt.mp hi))
    rw [Real.norm_eq_abs] at hi'
    refine ⟨i,?_⟩
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hi' with g|g
    · right
      exact Subtype.ext (show (v.val i+1)/2 = 1 by linarith)
    · left
      exact Subtype.ext (show (v.val i+1)/2 = 0 by linarith)

theorem inside (v : Disk L) (h : ‖v.val‖ < 1) : cube L v ∉ Cube.boundary L :=
  fun e => h.ne ((edge _).mp e)

theorem interior (u : L → I) (h : u ∉ Cube.boundary L) : ‖(ofCube u).val‖ < 1 :=
  lt_of_le_of_ne (bound _) fun e => h (by rw [← to_of u];exact (edge _).mpr e)

end Disk

end Barratt.Cellular

end

/-! Pointed cell structures for products with collapsed faces. -/
noncomputable section
namespace Barratt.Cellular

open scoped unitInterval
open Slot AS

abbrev Pointed (A : Based) {C : Type} (L : C → Type) [∀ i, Fintype (L i)] :=
  Cells ({A.pt} : Set A.carrier) L

namespace Cells

def cube (n : ℕ) : Cells (Cube.boundary (Fin n)) (fun _ : Unit => Fin n) where
  chart _ := Disk.cube _
  cover x := by
    by_cases h : x ∈ Cube.boundary (Fin n)
    · exact .inl h
    · exact .inr ⟨(),Disk.ofCube x,Disk.interior x h,Disk.to_of x⟩
  off _ v hv := Disk.inside v hv
  sep _ _ _ _ _ _ _ := Subsingleton.elim _ _
  inj _ _ _ _ _ e := Disk.inj e
  dim _ _ _ _ _ _ := le_rfl
  drop _ _ v w h g e := by
    have eq : v = w := Disk.inj e
    subst w
    exact (h.not_lt g).elim

variable {A B : Based} {C J : Type} {L : C → Type} {M : J → Type}
    [∀ i, Fintype (L i)] [∀ j, Fintype (M j)]

def smash (d : Pointed A L) (e : Pointed B M) : Pointed (A.smash B) (sumShape L M) :=
  (d.pair e).transport (A.pair B) (smash_collapse A B).onto
    (fun z => A.smash_eq_base_iff B z.1 z.2)
    (fun x y hy h => (((smash_collapse A B).off y x h.symm).resolve_left
      (fun a => hy ((A.smash_eq_base_iff B _ _).mp a))).symm)

abbrev shift (n : ℕ) (L : C → Type) := sumShape (fun _ : Unit => Fin n) L

def susp (d : Pointed A L) (n : ℕ) : Pointed (A.susp n) (shift n L) := by
  let f := (cube n).pair d
  refine f.transport (suspended A n) (susp_collapse A n).onto ?_ ?_
  · rintro ⟨t,x⟩
    exact ⟨fun h => susp_zero A n t x h,fun h => h.elim
      (fun g => suspended_boundary _ _ _ g _) (fun g => by
        change x = A.pt at g
        subst x
        exact suspended_base _ _ _)⟩
  · intro x y hy h
    exact (((susp_collapse A n).off y x h.symm).resolve_left
      (fun g => hy (susp_zero A n y.1 y.2 g))).symm

end Cells

end Barratt.Cellular

end

/-! A pair of characteristic disks for a pointed two-cell complex. -/
noncomputable section
namespace Barratt.Cellular

open Set

def Shape (L M : Type) : Bool → Type
  | false => L
  | true => M

instance shapes (L M : Type) [Fintype L] [Fintype M] (b : Bool) : Fintype (Shape L M b) :=
  match b with
  | false => inferInstanceAs (Fintype L)
  | true => inferInstanceAs (Fintype M)

structure Two (A : Based) (L M : Type) [Fintype L] [Fintype M] where
  low : C(Disk L,A.carrier)
  high : C(Disk M,A.carrier)
  cover (z : A.carrier) : z ∈ range low ∨ z ∈ range high
  base : A.pt ∈ range low
  edge (v : Disk L) : ‖v.val‖ = 1 → low v = A.pt
  side (v : Disk M) : ‖v.val‖ = 1 → high v ∈ range low
  inside (v : Disk L) : ‖v.val‖ < 1 → low v ≠ A.pt
  outside (v : Disk M) : ‖v.val‖ < 1 → high v ∉ range low
  injectLow (v w : Disk L) : ‖v.val‖ < 1 → ‖w.val‖ < 1 → low v = low w → v = w
  injectHigh (v w : Disk M) : ‖v.val‖ < 1 → ‖w.val‖ < 1 → high v = high w → v = w
  lt : Fintype.card L < Fintype.card M

namespace Two
variable {A : Based} {L M : Type} [Fintype L] [Fintype M] (d : Two A L M)

def chart : (i : Bool) → C(Disk (Shape L M i),A.carrier)
  | false => d.low
  | true => d.high

theorem bottom {z : A.carrier} (h : z ∈ range d.low) :
    z = A.pt ∨ ∃ v : Disk L, ‖v.val‖ < 1 ∧ d.low v = z := by
  obtain ⟨v,rfl⟩ := h
  rcases (Disk.bound v).eq_or_lt with g|g
  · exact .inl (d.edge v g)
  · exact .inr ⟨v,g,rfl⟩

theorem off (i : Bool) (v : Disk (Shape L M i)) (h : ‖v.val‖ < 1) :
    d.chart i v ≠ A.pt := by
  cases i with
  | false => exact d.inside _ h
  | true => exact fun g => d.outside _ h (g.symm ▸ d.base)

theorem rise (v : Disk L) (w : Disk M) (h : ‖w.val‖ < 1) : d.low v ≠ d.high w :=
  fun e => d.outside w h ⟨v,e⟩

def cells : Pointed A (Shape L M) where
  chart := d.chart
  cover z := by
    have H (h : z ∈ range d.low) : z ∈ ({A.pt} : Set A.carrier) ∨
        ∃ i, ∃ v : Disk (Shape L M i), ‖v.val‖ < 1 ∧ d.chart i v = z := by
      rcases d.bottom h with e|⟨v,hv,e⟩
      · exact .inl e
      · exact .inr ⟨false,v,hv,e⟩
    rcases d.cover z with a|⟨v,hv⟩
    · exact H a
    rcases (Disk.bound v).eq_or_lt with e|e
    · exact H (hv ▸ d.side _ e)
    · exact .inr ⟨true,v,e,hv⟩
  off := d.off
  sep i j v w h g u := by
    cases i <;> cases j
    · rfl
    · exact (d.rise _ _ g u).elim
    · exact (d.rise _ _ h u.symm).elim
    · rfl
  inj i v w h g u := by
    cases i
    · exact d.injectLow _ _ h g u
    · exact d.injectHigh _ _ h g u
  dim i j v w g u := by
    cases i <;> cases j
    · exact le_rfl
    · exact (d.rise _ _ g u).elim
    · exact d.lt.le
    · exact le_rfl
  drop i j v w h g u := by
    have hn := d.off j w g
    cases i with
    | false => exact (hn (u.symm.trans (d.edge _ h))).elim
    | true =>
      cases j with
      | false => exact d.lt
      | true => exact (d.outside _ g (u ▸ d.side v h)).elim

end Two

end Barratt.Cellular

end

/-! A characteristic map for the bottom sphere and the two cells
of the reduced Moore cone. -/
noncomputable section
namespace Barratt.Cellular

open scoped unitInterval
open Set CubeMap

variable {N M : Type} [Fintype N] [Fintype M] {A D : Based}

def twoCells (i : D.Map A) (hi : Function.Injective i.f) (p : Rep N D) (hp : Chart.Good p)
    (q : C(Disk M,A.carrier)) (h : Fintype.card N < Fintype.card M)
    (cover : ∀ z, z ∈ range i.f ∨ z ∈ range q)
    (edge : ∀ v : Disk M, ‖v.val‖ = 1 → q v ∈ range i.f)
    (off : ∀ v : Disk M, ‖v.val‖ < 1 → q v ∉ range i.f)
    (inj : ∀ v w : Disk M, ‖v.val‖ < 1 → ‖w.val‖ < 1 → q v = q w → v = w) :
    Two A N M := by
  let l := i.f.comp (p.val.comp (Disk.cube N))
  have R : range l = range i.f := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩; exact ⟨_,rfl⟩
    · rintro ⟨w,rfl⟩
      obtain ⟨u,rfl⟩ := hp.1 w
      exact ⟨Disk.ofCube u,by change i.f (p (Disk.cube _ (Disk.ofCube u))) = _;rw [Disk.to_of]⟩
  have P (v : Disk N) (hv : ‖v.val‖ < 1) : p (Disk.cube N v) ≠ D.pt :=
    fun e => Disk.inside v hv ((hp.2.1 _).mp e)
  exact
    { low := l
      high := q
      cover := fun z => by rw [R];exact cover z
      base := by rw [R];exact ⟨D.pt,i.base⟩
      edge := fun v hv => (congrArg i.f (p.property _ ((Disk.edge _).mpr hv))).trans i.base
      side := fun v hv => by rw [R];exact edge v hv
      inside := fun v hv e => P v hv (hi (e.trans i.base.symm))
      outside := fun v hv => by rw [R];exact off v hv
      injectLow := fun v _ hv _ e => Disk.inj (hp.2.2 _ _ (hi e) (P v hv))
      injectHigh := inj
      lt := h }

abbrev MDir := Fin 1 ⊕ Unit

def mooreRoof : C(Disk MDir, Moore2.carrier) :=
  ⟨fun z => Slot.coneCircle (Disk.cube _ z (.inl 0),Disk.cube _ z (.inr ())),by fun_prop⟩

theorem roof_pinched (v : Disk MDir) :
    pinchMoore.f (mooreRoof v) = Chart.susp 1 Chart.one (Disk.cube _ v) := rfl

theorem roof_iff (v : Disk MDir) :
    mooreRoof v ∈ range bottom.f ↔ ‖v.val‖ = 1 := by
  change (∃ a, bottom.f a = mooreRoof v) ↔ _
  rw [← AS.moore_pair.fiber,roof_pinched,← Disk.edge]
  exact (Chart.susp_good 1 _ Chart.one_good).2.1 _

def moore : Two Moore2 Unit MDir := by
  refine twoCells bottom AS.moore_pair.inj _ Chart.one_good mooreRoof (by simp [MDir])
    ?_ (fun v => (roof_iff v).mpr) (fun v hv h => hv.ne ((roof_iff v).mp h)) ?_
  · intro z
    refine Quot.inductionOn z ?_
    rintro (x|⟨t,x⟩)
    · exact .inl ⟨x,rfl⟩
    obtain ⟨u,rfl⟩ := Chart.circle_surjective x
    let a : MDir → I := Sum.elim (fun _ => t) (fun _ => u)
    right
    refine ⟨Disk.ofCube a,?_⟩
    simp only [mooreRoof,ContinuousMap.coe_mk,Disk.to_of]
    rfl
  · intro v w hv _ e
    have H := congrArg pinchMoore.f e
    rw [roof_pinched,roof_pinched] at H
    exact Disk.inj ((Chart.susp_good 1 _ Chart.one_good).2.2 _ _ H (fun he =>
      hv.ne ((Disk.edge _).mp (((Chart.susp_good 1 _ Chart.one_good).2.1 _).mp he))))

end Barratt.Cellular

end

/-! Characteristic maps for the quaternionic plane and the four cells
of the space in the theorem, with their actual dimensions. -/
noncomputable section
namespace Barratt.Cellular

open scoped unitInterval OnePoint
open Set Topology Radial HopfCone Characteristic

theorem polar_quot : IsQuotientMap polar := by
  letI : CompactSpace S7 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact IsQuotientMap.of_surjective_continuous onto polar.continuous

theorem factors : Function.FactorsThrough top polar := by
  rintro ⟨t,q⟩ ⟨s,w⟩ h
  obtain ⟨rfl,a|rfl⟩ := (equality t s q w).mp h
  · subst t; exact top_one q w
  · rfl

def upper : C(Disk8,HP2.carrier) := polar_quot.lift top factors

theorem upper_polar (t : I) (q : S7) : upper (polar (t,q)) = top (t,q) :=
  DFunLike.congr_fun (polar_quot.lift_comp top factors) (t,q)

theorem upper_iff (v : Disk8) : upper v ∈ range CellMap.low.f ↔ ‖v.val‖ = 1 := by
  obtain ⟨⟨t,q⟩,rfl⟩ := onto v
  rw [upper_polar,radius]
  change top (t,q) ∈ range lower ↔ _
  rw [top_mem_lower_iff]
  constructor
  · rintro rfl; simp
  · intro h
    exact Subtype.ext (show (t:ℝ) = 0 by linarith)

theorem upper_inj (v w : Disk8) (hv : ‖v.val‖ < 1) (hw : ‖w.val‖ < 1)
    (e : upper v = upper w) : v = w := by
  obtain ⟨⟨t,q⟩,rfl⟩ := onto v
  obtain ⟨⟨s,z⟩,rfl⟩ := onto w
  rw [upper_polar,upper_polar] at e
  rw [radius] at hv hw
  exact (equality t s q z).mpr (HopfCell.interior_equal
    (by rintro rfl; norm_num at hv) (by rintro rfl; norm_num at hw) e)

def plane : Two HP2 (Fin 4) (Fin 8) :=
  twoCells CellMap.low AS.plane_pair.inj _ Chart.four_good upper (by simp)
    (by
      intro z
      obtain ⟨⟨t,q⟩,rfl⟩ := top_surjective z
      exact .inr ⟨_,upper_polar _ _⟩)
    (fun v => (upper_iff v).mpr)
    (fun v hv h => hv.ne ((upper_iff _).mp h)) upper_inj

abbrev labelShape := Cells.sumShape (Shape Unit MDir) (Shape (Fin 4) (Fin 8))
abbrev shape (k : ℕ) := Cells.shift k labelShape

def label : Pointed (Moore2.smash HP2) labelShape := moore.cells.smash plane.cells

theorem four_cells : Fintype.card (Unit × Bool × Bool) = 4 := by simp

theorem all_dimensions (k : ℕ) (u v : Bool) :
    Fintype.card (shape k ((),u,v)) = k + (if u then 2 else 1) + (if v then 8 else 4) := by
  change Fintype.card (Fin k ⊕ Shape Unit MDir u ⊕ Shape (Fin 4) (Fin 8) v) = _
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin]
  cases u <;> cases v
  · change k + (Fintype.card Unit + Fintype.card (Fin 4)) = _
    simp [Nat.add_assoc]
  · change k + (Fintype.card Unit + Fintype.card (Fin 8)) = _
    simp [Nat.add_assoc]
  · change k + (Fintype.card MDir + Fintype.card (Fin 4)) = _
    simp [MDir,Nat.add_assoc]
  · change k + (Fintype.card MDir + Fintype.card (Fin 8)) = _
    simp [MDir,Nat.add_assoc]

theorem lower_bound (k : ℕ) (i : Unit × Bool × Bool) :
    k + 5 ≤ Fintype.card (shape k i) := by
  rcases i with ⟨⟨⟩,u,v⟩
  rw [all_dimensions]
  split <;> split <;> omega

def yCells : Pointed Y (shape 18) := label.susp 18
def zCells : Pointed Z (shape 17) := label.susp 17
def xCells : Pointed X (shape 19) := label.susp 19

end Barratt.Cellular

end

/-! The cells of J_(m+1) modulo J_m are tuples of non-base cells.
This gives a direct dimension estimate for maps from compacta. -/
noncomputable section
namespace Barratt.Cellular

open Set Function Height Reduced

variable {A : Based} {m : ℕ}

def lower (A : Based) (m : ℕ) : Set (St A (m+1)) :=
  {z | size A z.val ≤ m}

theorem lower_closed (A : Based) [CompactSpace A.carrier] [T2Space A.carrier] (m : ℕ) :
    IsClosed (lower A m) := by
  have E : lower A m = range (inc A (Nat.le_succ m)) := by
    ext x
    constructor
    · intro h
      exact ⟨sub A x.val h,rfl⟩
    · rintro ⟨v,rfl⟩
      exact size_le v
  rw [E]
  exact (isCompact_range (inc _ _).continuous).isClosed

variable {C : Type} {L : C → Type} [∀ i, Fintype (L i)] (d : Pointed A L)

def stageCells (d : Pointed A L) (m : ℕ) : Cells (lower A m)
    (fun p : Fin (m+1) → C => Cells.axes L p) :=
  (d.powers (m+1)).transport (proj A (m+1)) (proj_surj _ _)
    (small_iff (A := A) (m := m)) (fun _ _ hy h =>
      (exact_unique (congrArg Subtype.val h.symm) ((exact_size _).mpr hy)).symm)

variable {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [CompactSpace A.carrier] [T2Space A.carrier] [Fintype C]

include d in
theorem reduce_stage (h : ∀ p : Fin (m+1) → C, Avoid K (Cells.axes L p))
    (f : C(K,St A (m+1))) :
    ∃ g : C(K,St A m), f.HomotopicRel ((inc A (Nat.le_succ m)).comp g) (f ⁻¹' lower A m) := by
  obtain ⟨u,hu,H⟩ := (stageCells d m).approximate (lower_closed A m) h f
  let g : C(K,St A m) := ⟨fun x => sub A (u x).val (hu x),
    u.continuous.subtype_val.subtype_mk _⟩
  exact ⟨g,H⟩

include d in
theorem reduce_dim {N : Type} [Fintype N] (a : C(K,N → ℝ)) (ha : Injective a)
    {r : ℕ} (h : ∀ i, r ≤ Fintype.card (L i)) (b : Fintype.card N < (m+1)*r)
    (f : C(K,St A (m+1))) :
    ∃ g : C(K,St A m),
      ((incl A (m+1)).f.comp f).Homotopic ((incl A m).f.comp g) := by
  obtain ⟨g,H⟩ := reduce_stage d (fun p => avoid a ha (b.trans_le (Cells.dimension _ h p))) f
  exact ⟨g,(ContinuousMap.Homotopic.refl (incl A (m+1)).f).comp H.homotopic⟩

end Barratt.Cellular

end

/-! The 101-sphere adjoint may already be read on the fourth stage.
The fifth stage has relative cell dimensions at least 115. -/
noncomputable section
namespace Barratt.Cellular

open Height CubeMap Reduced LoopFam
attribute [local instance] AS.cube_t2 AS.sphere_compact Y_t2 Y_compact X_t2

theorem to_four (f : C(K,(J Y).carrier)) :
    ∃ g : C(K,St Y 4), f.Homotopic ((incl Y 4).f.comp g) := by
  obtain ⟨v,hv⟩ := to_five f
  obtain ⟨g,hg⟩ := reduce_dim (m := 4) yCells (embed Sphere.I101) (embed_inj _)
    (lower_bound 18) (by rw [Fintype.card_option,Sphere.dimension];decide) v
  exact ⟨g,hv.trans hg⟩

def stageEval (n : ℕ) : LoopFam (St Y n) X := (eval Collar.mixed).comp (incl Y n).f

theorem through_four (p : LoopFam K X) :
    ∃ g : C(K,St Y 4), cls p = cls ((stageEval 4).comp g) := by
  haveI : CompactSpace Z.sus.carrier := Y_compact
  haveI : T2Space Z.sus.carrier := Y_t2
  obtain ⟨f,h⟩ := onto_suspension Z Collar.mixed p
  obtain ⟨g,e⟩ := to_four f
  exact ⟨g,h.trans (cls_of_homotopic ((ContinuousMap.Homotopic.refl (eval Collar.mixed)).comp e))⟩

theorem stage_upper (h : idClass Y ^ 4 = 1) (n : ℕ) (hn : n ≤ 5) : cls (stageEval n) ^ 16 = 1 := by
  haveI : T2Space Z.sus.sus.carrier := X_t2
  haveI : CompactSpace Z.sus.carrier := Y_compact
  haveI : T2Space Z.sus.carrier := Y_t2
  exact stage_power Z Collar.mixed h Height.four hn

theorem detects (p : Rep (Fin 102) X) (h : cl p ^ 8 ≠ 1) :
    cls (Height.family p) ^ 8 ≠ 1 := by
  intro e
  apply h
  change cl p ^ (2^3) = 1
  rw [← cl_repeat 0]
  exact family_null _ ((family_pow p 3).trans e)

theorem stage_lower (p : Rep (Fin 102) X) (h : cl p ^ 8 ≠ 1) :
    cls (stageEval 4) ^ 8 ≠ 1 := by
  obtain ⟨f,e⟩ := through_four (Height.family p)
  intro k
  apply detects p h
  rw [e]
  exact pre_power f _ k

end Barratt.Cellular

end
