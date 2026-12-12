import Barratt.AS.Unroll
import Barratt.Height.Elbow

/-! The suspension coordinates in the open top stratum, damped down
to zero on its entire boundary, including the faces of the labels. -/
noncomputable section
namespace Barratt.Height

open Reduced Slot Topology
open scoped unitInterval
attribute [local instance] Based.susp_compact Based.susp_t2

variable {W : Based} {m d : ℕ}

abbrev Times (d m : ℕ) := Fin m × Fin d
abbrev Box (W : Based) (d : ℕ) := (Fin d → I) × W.carrier
abbrev Raw (W : Based) (d m : ℕ) := Fin m → Box W d

def labels (W : Based) (d m : ℕ) : C(Raw W d m,Tups (W.susp d) m) :=
  ⟨fun z i => suspended W d (z i),by fun_prop⟩

def pack (W : Based) (d m : ℕ) : C(Raw W d m,St (W.susp d) m) :=
  (proj _ _).comp (labels W d m)

theorem pack_surj (W : Based) (d m : ℕ) : Function.Surjective (pack W d m) := by
  intro w
  obtain ⟨x,rfl⟩ := proj_surj (W.susp d) m w
  choose z hz using fun i => (AS.susp_collapse W d).onto (x i)
  exact ⟨z,congrArg (proj _ _) (funext hz)⟩

theorem pack_full (z : Raw W d m) :
    size (W.susp d) (pack W d m z).val = m ↔ ∀ i, suspended W d (z i) ≠ (W.susp d).pt := by
  refine (exact_size (labels W d m z)).trans ?_
  exact not_exists

theorem pack_unique {z w : Raw W d m} (h : pack W d m z = pack W d m w)
    (hz : size (W.susp d) (pack W d m z).val = m) : z = w := by
  have he : labels W d m z = labels W d m w :=
    exact_unique (congrArg Subtype.val h) hz
  funext i
  exact ((AS.susp_collapse W d).off _ _ (congrFun he i)).resolve_left ((pack_full z).mp hz i)

variable (c : PointCollar W)

def gate (d : ℕ) : C(Box W d,I) :=
  ⟨fun b => c.cut b.2 * ∏ j, Collar.interval.cut (b.1 j),by fun_prop⟩

def scale (d m : ℕ) : C(Raw W d m,I) :=
  ⟨fun z => ∏ i, gate c d (z i),by fun_prop⟩

theorem gate_zero (b : Box W d) (h : suspended W d b = (W.susp d).pt) :
    gate c d b = 0 := by
  obtain ⟨t,x⟩ := b
  change c.cut x * ∏ j, Collar.interval.cut (t j) = 0
  rcases AS.susp_zero W d t x h with ⟨j,hj⟩|rfl
  · rw [Finset.prod_eq_zero (Finset.mem_univ j) (Collar.interval.zero _ hj),mul_zero]
  · rw [c.zero _ rfl,zero_mul]

theorem scale_zero (z : Raw W d m) (h : size (W.susp d) (pack W d m z).val ≠ m) :
    scale c d m z = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp (mt (pack_full z).mpr h)
  exact Finset.prod_eq_zero (Finset.mem_univ i) (gate_zero c _ (not_not.mp hi))

theorem gate_one (b : Box W d) (hb : c.cut b.2 = 1)
    (ht : ∀ j, |(b.1 j : ℝ)-1/2| ≤ 1/4) : gate c d b = 1 := by
  change c.cut b.2 * ∏ j, Collar.interval.cut (b.1 j) = 1
  rw [hb,one_mul]
  apply Finset.prod_eq_one
  intro j _
  apply Set.projIcc_of_right_le zero_le_one
  have h := abs_le.mp (ht j)
  change 1 ≤ 4 * min (b.1 j:ℝ) (1-(b.1 j:ℝ))
  rw [← div_le_iff₀' (by norm_num : (0:ℝ)<4)]
  exact le_min (by linarith) (by linarith)

theorem scale_one (z : Raw W d m) (hb : ∀ i, c.cut (z i).2 = 1)
    (ht : ∀ i j, |((z i).1 j : ℝ)-1/2| ≤ 1/4) : scale c d m z = 1 := by
  change ∏ i, gate c d (z i) = 1
  exact Finset.prod_eq_one fun i _ => gate_one c _ (hb i) (ht i)

def fields (d m : ℕ) : C(Raw W d m,Times d m → ℝ) :=
  ⟨fun z i => (scale c d m z:ℝ) * (((z i.1).1 i.2 : ℝ)-1/2),by fun_prop⟩

theorem fields_eq {z w : Raw W d m} (h : pack W d m z = pack W d m w) :
    fields c d m z = fields c d m w := by
  by_cases a : size (W.susp d) (pack W d m z).val = m
  · rw [pack_unique h a]
  have b : size (W.susp d) (pack W d m w).val ≠ m := h ▸ a
  funext i
  simp [fields,scale_zero c z a,scale_zero c w b]

variable [CompactSpace W.carrier] [T2Space W.carrier]

theorem pack_quot (W : Based) [CompactSpace W.carrier] [T2Space W.carrier] (d m : ℕ) :
    IsQuotientMap (pack W d m) :=
  IsQuotientMap.of_surjective_continuous (pack_surj W d m) (pack W d m).continuous

def vector (d m : ℕ) : C(St (W.susp d) m, Times d m → ℝ) :=
  (pack_quot W d m).lift (fields c d m) (fun _ _ h => fields_eq c h)

theorem vector_pack (z : Raw W d m) : vector c d m (pack W d m z) = fields c d m z :=
  DFunLike.congr_fun ((pack_quot W d m).lift_comp (fields c d m) (fun _ _ h => fields_eq c h)) z

end Barratt.Height

end

/-! A perturbation which fixes lower strata and a subsequent
deformation of the alphabet which respects all deletions. -/
noncomputable section
namespace Barratt.Height

open Reduced Slot Topology
open scoped unitInterval
attribute [local instance] Based.susp_compact Based.susp_t2

variable {W : Based} {m d : ℕ} (c : PointCollar W)

abbrev Tilt (d m : ℕ) := I × (Times d m → ℝ)

def tilt (d m : ℕ) : C(Raw W d m × Tilt d m, Raw W d m) :=
  ⟨fun p i => (fun j => clip (((p.1 i).1 j).val +
    p.2.1.val * (scale c d m p.1).val * p.2.2 (i,j)), (p.1 i).2),by fun_prop⟩

theorem tilt_lower (z : Raw W d m) (t : Tilt d m)
    (hz : size (W.susp d) (pack W d m z).val ≠ m) : tilt c d m (z,t) = z := by
  funext i
  apply Prod.ext
  · funext j
    simp [tilt,scale_zero c z hz,clip_val]
  · rfl

theorem tilt_zero (z : Raw W d m) (v : Times d m → ℝ) : tilt c d m (z,(0,v)) = z := by
  funext i
  apply Prod.ext
  · funext j
    simp [tilt,clip_val]
  · rfl

theorem tilt_eq {z w : Raw W d m} (t : Tilt d m) (h : pack W d m z = pack W d m w) :
    pack W d m (tilt c d m (z,t)) = pack W d m (tilt c d m (w,t)) := by
  by_cases a : size (W.susp d) (pack W d m z).val = m
  · rw [pack_unique h a]
  have b : size (W.susp d) (pack W d m w).val ≠ m := h ▸ a
  rw [tilt_lower c z t a,tilt_lower c w t b,h]

def tighten (d : ℕ) (η : ℝ) : C(I × Box W d, Box W d) :=
  ⟨fun p => (fun j => blend (p.1,p.2.1 j,squeeze η (p.2.1 j)),
    c.move (p.2.2,p.1)),by fun_prop⟩

theorem tighten_start (η : ℝ) (b : Box W d) : tighten c d η (0,b) = b := by
  apply Prod.ext
  · funext j
    exact blend_left _ _
  · exact c.start _

variable {η : ℝ} (hη : 0 < η) (h : η ≤ 1/8)

include hη h in
theorem tighten_pts (t : I) (b : Box W d) (hb : suspended W d b = (W.susp d).pt) :
    suspended W d (tighten c d η (t,b)) = (W.susp d).pt := by
  obtain ⟨u,x⟩ := b
  rcases AS.susp_zero W d u x hb with ⟨j,hj⟩|rfl
  · refine suspended_boundary W d _ ⟨j,?_⟩ _
    change blend (t,u j,squeeze η (u j)) = 0 ∨ blend (t,u j,squeeze η (u j)) = 1
    rcases hj with hj|hj
    · left; rw [hj,squeeze_zero hη h,blend_same]
    · right; rw [hj,squeeze_one hη h,blend_same]
  · change suspended W d (_,c.move (W.pt,t)) = _
    rw [c.fixed _ rfl,suspended_base]

theorem tighten_full (b : Box W d)
    (hb : suspended W d (tighten c d η (1,b)) ≠ (W.susp d).pt) :
    c.cut b.2 = 1 ∧ ∀ j, inner (squeeze η (b.1 j)) := by
  let v := tighten c d η (1,b)
  constructor
  · by_contra hn
    have e : v.2 = W.pt := c.final _ hn
    apply hb
    change suspended W d (v.1,v.2) = _
    rw [e,suspended_base]
  · intro j
    have e : v.1 j = squeeze η (b.1 j) := blend_right _ _
    rw [← e]
    exact ⟨fun a => hb (suspended_boundary W d v.1 ⟨j,.inl a⟩ v.2),
      fun a => hb (suspended_boundary W d v.1 ⟨j,.inr a⟩ v.2)⟩

def shrink (d m : ℕ) (η : ℝ) : C(I × Raw W d m,Raw W d m) :=
  ⟨fun p i => tighten c d η (p.1,p.2 i),by fun_prop⟩

variable [CompactSpace W.carrier] [T2Space W.carrier]

include hη h in
theorem shrink_eq (t : I) {z w : Raw W d m} (e : pack W d m z = pack W d m w) :
    pack W d m (shrink c d m η (t,z)) = pack W d m (shrink c d m η (t,w)) := by
  let k : C(Box W d,(W.susp d).carrier) :=
    ⟨fun b => suspended W d (tighten c d η (t,b)),by fun_prop⟩
  let u := (AS.susp_collapse W d).descendMap (E := W.susp d) k (tighten_pts c hη h t)
  have he (v : Raw W d m) : (Reduced.map u).f (pack W d m v).val =
      (pack W d m (shrink c d m η (t,v))).val := by
    change word _ ((List.ofFn (labels W d m v)).map u.f) =
      word _ (List.ofFn (labels W d m (shrink c d m η (t,v))))
    rw [List.map_ofFn]
    exact congrArg (word _ ∘ List.ofFn) (funext fun i =>
      AS.Collapse.descendMap_apply (AS.susp_collapse W d) k (tighten_pts c hη h t) (v i))
  apply Subtype.ext
  rw [← he,← he,e]

end Barratt.Height

end

/-! A parameterized deformation on a stage. The perturbing vector
may depend on the point of the source. Its variation in an ordinary
Euclidean space lets us descend before making that substitution. -/
noncomputable section
namespace Barratt.Height

open Reduced Slot Topology
open scoped unitInterval
attribute [local instance] Based.susp_compact Based.susp_t2

variable {W : Based} {m d : ℕ} (c : PointCollar W)
    {η : ℝ} (hη : 0 < η) (h : η ≤ 1/8)

def bend (d m : ℕ) (η : ℝ) : C(Raw W d m × Tilt d m,Raw W d m) :=
  ⟨fun p => shrink c d m η (p.2.1,tilt c d m p),by fun_prop⟩

theorem bend_start (z : Raw W d m) (v : Times d m → ℝ) : bend c d m η (z,(0,v)) = z := by
  change shrink c d m η (0,tilt c d m (z,(0,v))) = z
  rw [tilt_zero]
  exact funext fun _ => tighten_start c η _

include hη h in
theorem shorten (z : Raw W d m) (v : Times d m → ℝ)
    (hv : ∀ i, |v i| < 1/8) (ha : ∃ i, η ≤ |v i + fields c d m z i|) :
    size (W.susp d) (pack W d m (bend c d m η (z,(1,v)))).val ≠ m := by
  intro full
  have E := (pack_full _).mp full
  let w := tilt c d m (z,(1,v))
  have wh (i : Fin m) : c.cut (z i).2 = 1 ∧ ∀ j,
      inner (squeeze η (clip (((z i).1 j).val + (scale c d m z).val * v (i,j)))) := by
    have e := tighten_full c (η := η) (w i) (E i)
    simpa only [w,tilt,ContinuousMap.coe_mk,show ((1:I):ℝ) = 1 from rfl,one_mul] using e
  have hs : scale c d m z = 1 :=
    scale_one c z (fun i => (wh i).1)
      (fun i j => small_tilt hη h _ _ _ (hv (i,j)) ((wh i).2 j))
  obtain ⟨⟨i,j⟩,hi⟩ := ha
  have ht := squeeze_inner hη h ((wh i).2 j)
  simp only [fields,ContinuousMap.coe_mk,hs,show ((1:I):ℝ) = 1 from rfl,one_mul] at hi ht
  rw [show v (i,j) + (((z i).1 j).val-1/2) = ((z i).1 j).val + v (i,j) - 1/2 by ring] at hi
  exact ht.not_ge hi

variable [CompactSpace W.carrier] [T2Space W.carrier]

def bendingRaw (d m : ℕ) (η : ℝ) : C(Raw W d m,C(Tilt d m,St (W.susp d) m)) :=
  ((pack W d m).comp (bend c d m η)).curry

include hη h in
theorem bending_fac (d m : ℕ) :
    Function.FactorsThrough (bendingRaw c d m η) (pack W d m) := by
  intro z w e
  exact ContinuousMap.ext fun t => shrink_eq c hη h t.1 (tilt_eq c t e)

def deform (d m : ℕ) (hη : 0 < η) (h : η ≤ 1/8) :
    C(St (W.susp d) m,C(Tilt d m,St (W.susp d) m)) :=
  (pack_quot W d m).lift (bendingRaw c d m η) (bending_fac c hη h d m)

theorem deform_pack (z : Raw W d m) (t : Tilt d m) :
    deform c d m hη h (pack W d m z) t = pack W d m (bend c d m η (z,t)) :=
  DFunLike.congr_fun (DFunLike.congr_fun
    ((pack_quot W d m).lift_comp _ (bending_fac c hη h d m)) z) t

theorem deform_start (w : St (W.susp d) m) (v : Times d m → ℝ) :
    deform c d m hη h w (0,v) = w := by
  obtain ⟨z,rfl⟩ := pack_surj W d m w
  rw [deform_pack,bend_start]

theorem deform_end (w : St (W.susp d) (m+1)) (v : Times d (m+1) → ℝ)
    (hv : ∀ i, |v i| < 1/8) (ha : ∃ i, η ≤ |v i + vector c d (m+1) w i|) :
    size (W.susp d) (deform c d (m+1) hη h w (1,v)).val ≤ m := by
  obtain ⟨z,rfl⟩ := pack_surj W d (m+1) w
  rw [vector_pack] at ha
  rw [deform_pack]
  exact Nat.le_of_lt_succ (lt_of_le_of_ne (size_le _) (shorten c hη h z v hv ha))

end Barratt.Height

end
