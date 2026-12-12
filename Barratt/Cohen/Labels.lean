import Barratt.Cohen.Stage
import Barratt.Cohen.Formula

/-! The quotient from a James stage to the corresponding smash power.
Pullback along the tuple projection is injective on loop classes. -/
noncomputable section
namespace Barratt.Cohen

open Height LoopFam Reduced Topology
open scoped unitInterval

variable {A E : Based} {m : ℕ}

def Layer (A : Based) (m : ℕ) : Based :=
  Based.collapse ⟨Tups A m,fun _ => A.pt⟩ (fun x => x ∈ wedge A m)

def q (A : Based) (m : ℕ) : C(Tups A m,(Layer A m).carrier) :=
  ⟨Quot.mk _,continuous_quot_mk⟩

theorem q_base [NeZero m] {x : Tups A m} (h : x ∈ wedge A m) :
    q A m x = (Layer A m).pt := Quot.sound ⟨h,0,rfl⟩

theorem q_surj (A : Based) (m : ℕ) : Function.Surjective (q A m) :=
  fun x => Quot.inductionOn x (fun y => ⟨y,rfl⟩)

theorem factors (A : Based) (m : ℕ) : Function.FactorsThrough (q A m) (proj A m) := by
  intro x y he
  rcases eq_or_wedge (show tup A m x = tup A m y from congrArg Subtype.val he) with rfl|e
  · rfl
  · exact Quot.sound e

instance layer_compact [CompactSpace A.carrier] : CompactSpace (Layer A m).carrier :=
  (q_surj A m).compactSpace (q A m).continuous

variable [CompactSpace A.carrier] [T2Space A.carrier]

def Q (A : Based) [CompactSpace A.carrier] [T2Space A.carrier] (m : ℕ) :
    C(St A m,(Layer A m).carrier) :=
  (proj_quot A m).lift (q A m) (factors A m)

theorem Q_proj (A : Based) [CompactSpace A.carrier] [T2Space A.carrier] (m : ℕ) :
    (Q A m).comp (proj A m) = q A m :=
  (proj_quot A m).lift_comp _ _

theorem Q_at (x : Tups A m) : Q A m (proj A m x) = q A m x :=
  ContinuousMap.congr_fun (Q_proj A m) x

theorem Q_below (w : St A (m+1)) (h : size A w.val ≤ m) :
    Q A (m+1) w = (Layer A (m+1)).pt := by
  obtain ⟨x,rfl⟩ := proj_surj A _ w
  rw [Q_at]
  exact q_base ((small_iff x).mp h)

theorem Q_surj (A : Based) [CompactSpace A.carrier] [T2Space A.carrier] (m : ℕ) :
    Function.Surjective (Q A m) := by
  intro z
  obtain ⟨x,rfl⟩ := q_surj A m z
  exact ⟨_,Q_at x⟩

theorem Q_quot (A : Based) [CompactSpace A.carrier] [T2Space A.carrier] (m : ℕ) :
    IsQuotientMap (Q A m) := by
  refine ⟨⟨?_⟩,Q_surj A m⟩
  apply TopologicalSpace.ext
  funext s
  apply propext
  change IsOpen s ↔ IsOpen ((Q A m) ⁻¹' s)
  constructor
  · exact fun h => h.preimage (Q A m).continuous
  · intro h
    change IsOpen ((q A m) ⁻¹' s)
    rw [← Q_proj]
    exact h.preimage (proj A m).continuous

theorem pull_injective (c : PointCollar A) (m : ℕ) (E : Based) :
    Function.Injective (pre (proj A m) E) := by
  intro x y h
  obtain ⟨f,hf⟩ := repr_cls (x*y⁻¹)
  apply mul_inv_eq_one.mp
  rw [← hf]
  apply pull_null c
  rw [← pre_cls,hf,map_mul,map_inv,h,mul_inv_cancel]

theorem smash_rel (c : PointCollar A) [NeZero m]
    (f g : LoopFam (Layer A m).carrier E)
    (hf : f (Layer A m).pt = Path.refl E.pt) (hg : g (Layer A m).pt = Path.refl E.pt)
    (h : cls (f.comp (q A m)) = cls (g.comp (q A m))) :
    f.HomotopicRel g {(Layer A m).pt} := by
  have ef (x : Tups A m) (hx : x ∈ wedge A m) : f (q A m x) = Path.refl E.pt :=
    (congrArg f (q_base hx)).trans hf
  have eg (x : Tups A m) (hx : x ∈ wedge A m) : g (q A m x) = Path.refl E.pt :=
    (congrArg g (q_base hx)).trans hg
  obtain ⟨H⟩ := rel_wedge c ef eg h
  let k := (show C(Tups A m × I,Path E.pt E.pt) from
    ⟨fun z => H (z.2,z.1),by fun_prop⟩).curry
  let V : C((Layer A m).carrier,C(I,Path E.pt E.pt)) :=
    ⟨Quot.lift k (by
      intro x y e
      exact ContinuousMap.ext fun t => ((H.eq_fst t e.1).trans (ef _ e.1)).trans
        ((H.eq_fst t e.2).trans (ef _ e.2)).symm),continuous_quot_lift _ k.continuous⟩
  refine ⟨{ toFun := fun z => V z.2 z.1,continuous_toFun := by fun_prop
            map_zero_left := ?_,map_one_left := ?_,prop' := ?_ }⟩
  · intro y
    obtain ⟨x,rfl⟩ := q_surj A m y
    exact H.apply_zero x
  · intro y
    obtain ⟨x,rfl⟩ := q_surj A m y
    exact H.apply_one x
  · intro t y hy
    obtain rfl : y = (Layer A m).pt := hy
    exact H.eq_fst (x := fun _ => A.pt) t ⟨0,rfl⟩

end Barratt.Cohen

end

/-! A class trivial on each coordinate face is realized by a based
family on the smash power. The representative is normalized on all
faces before passing to the quotient. -/
noncomputable section
namespace Barratt.Cohen

open Height LoopFam Set
open scoped unitInterval

variable {A E : Based} {m : ℕ}

instance layer_t2 [CompactSpace A.carrier] [T2Space A.carrier] : T2Space (Layer A m).carrier := by
  apply collapse_t2 (fun x => x ∈ wedge A m)
  change IsClosed (wedge A m)
  have e : wedge A m = ⋃ i, {x : Tups A m | x i = A.pt} := by
    ext x; simp [wedge]
  rw [e]
  exact isClosed_iUnion_of_finite (fun i => isClosed_eq (continuous_apply i) continuous_const)

def reorder (A : Based) (p : Equiv.Perm (Fin m)) : C(Tups A m,Tups A m) :=
  ⟨fun x => x ∘ p,continuous_pi (fun i => continuous_apply (p i))⟩

theorem reorder_wedge (p : Equiv.Perm (Fin m)) {x : Tups A m} (h : x ∈ wedge A m) :
    reorder A p x ∈ wedge A m := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨i,rfl⟩ := p.surjective j
  exact ⟨i,hj⟩

def perm (A : Based) (p : Equiv.Perm (Fin m)) : (Layer A m).Map (Layer A m) where
  f := ⟨Quot.map (reorder A p) (fun _ _ h => ⟨reorder_wedge p h.1,reorder_wedge p h.2⟩),
    continuous_quot_map _ (reorder A p).continuous⟩
  base := rfl

theorem perm_proj (A : Based) (p : Equiv.Perm (Fin m)) :
    (perm A p).f.comp (q A m) = (q A m).comp (reorder A p) := rfl

variable (c : PointCollar A)

def eraseAll : List (Face (Tups A m)) :=
  (List.ofFn (id : Fin m → Fin m)).map (cutFace c)

def clean (f : LoopFam (Tups A m) E) := Face.seq (eraseAll c) f

theorem clean_zero (f : LoopFam (Tups A m) E) {x : Tups A m} (h : x ∈ wedge A m) :
    clean c f x = Path.refl E.pt := by
  obtain ⟨j,hj⟩ := h
  exact strip c _ f j (List.mem_ofFn.mpr ⟨j,rfl⟩) x hj

def onLayer [NeZero m] (f : LoopFam (Tups A m) E) : (Layer A m).Map (loops E) where
  f := ⟨Quot.lift (clean c f) (fun _ _ h => (clean_zero c f h.1).trans (clean_zero c f h.2).symm),
    continuous_quot_lift _ (clean c f).continuous⟩
  base := clean_zero c f (x := fun _ => A.pt) ⟨0,rfl⟩

variable [CompactSpace A.carrier] [T2Space A.carrier]

theorem clean_cls [NeZero m] (f : LoopFam (Tups A m) E)
    (h : ∀ i, pre (axis A i).drop E (cls f) = 1) :
    cls ((onLayer c f).f.comp (q A m)) = cls f := by
  apply Face.seq_cls
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  exact (pre_cls (axis A i).drop f).symm.trans (h i)

theorem clean_perm [NeZero m] (f : LoopFam (Tups A m) E)
    (h : ∀ i, pre (axis A i).drop E (cls f) = 1) (p : Equiv.Perm (Fin m)) :
    pre (q A m) E (cls ((onLayer c f).f.comp (perm A p).f)) = pre (reorder A p) E (cls f) := by
  rw [pre_cls,ContinuousMap.comp_assoc,perm_proj,← ContinuousMap.comp_assoc,← pre_cls,clean_cls c f h]

end Barratt.Cohen

end

/-! The two iterated Samelson products on the fourth smash power.
Their classes are characterized on the Cartesian product. -/
noncomputable section
namespace Barratt.Cohen

open Height LoopFam
open scoped commutatorElement
attribute [local instance] Y_compact Y_t2 X_t2

abbrev T := Tups Y 4
abbrev W := Layer Y 4
abbrev σ := Equiv.Perm (Fin 4)

def generator (i : Fin 4) : LoopFam T X := (unitLoop Collar.mixed).comp (axis Y i).get

def F : Frame (Fin 4) (G T X) := by
  haveI : LocallyCompactSpace Z.sus.carrier := Y_locallyCompact
  exact frame (A := Z) (D := X) Collar.mixed (unitLoop Collar.mixed) (unitLoop_pt _) 4

theorem letter_cls (i : Fin 4) : cls (generator i) = F.letter i := rfl

theorem letter_four (i : Fin 4) : F.letter i ^ 4 = 1 :=
  pre_power (axis Y i).get _ (unitLoop_pow Collar.mixed Fold.four)

def rawL := left (generator 0) (generator 1) (generator 2) (generator 3)
def rawM := splitPair (generator 0) (generator 1) (generator 2) (generator 3)

theorem rawL_cls : cls rawL = L (F.letter 0) (F.letter 1) (F.letter 2) (F.letter 3) :=
  left_cls _ _ _ _

theorem rawM_cls : cls rawM = M (F.letter 0) (F.letter 1) (F.letter 2) (F.letter 3) :=
  splitPair_cls _ _ _ _

theorem rawL_zero (i : Fin 4) : pre (axis Y i).drop X (cls rawL) = 1 := by
  change F.face i _ = 1
  rw [rawL_cls]
  fin_cases i <;> simp [L,F.zero]

theorem rawM_zero (i : Fin 4) : pre (axis Y i).drop X (cls rawM) = 1 := by
  change F.face i _ = 1
  rw [rawM_cls]
  fin_cases i <;> simp [M,F.zero]

def LY : W.Map (loops X) := onLayer Collar.mixed rawL
def MY : W.Map (loops X) := onLayer Collar.mixed rawM

def read (u : W.Map (loops X)) (p : σ) : LoopFam W.carrier X := u.f.comp (perm Y p).f

theorem read_base (u : W.Map (loops X)) (p : σ) : read u p W.pt = Path.refl X.pt :=
  (congrArg u.f (perm Y p).base).trans u.base

theorem permute_letter (p : σ) (i : Fin 4) :
    pre (reorder Y p) X (F.letter i) = F.letter (p i) := by
  rw [← letter_cls,pre_cls]
  rfl

theorem readL (p : σ) : pre (q Y 4) X (cls (read LY p)) =
    L (F.letter (p 0)) (F.letter (p 1)) (F.letter (p 2)) (F.letter (p 3)) := by
  rw [read,LY,clean_perm Collar.mixed rawL rawL_zero,rawL_cls]
  simp [L,permute_letter]

theorem readM (p : σ) : pre (q Y 4) X (cls (read MY p)) =
    M (F.letter (p 0)) (F.letter (p 1)) (F.letter (p 2)) (F.letter (p 3)) := by
  rw [read,MY,clean_perm Collar.mixed rawM rawM_zero,rawM_cls]
  simp [M,permute_letter]

end Barratt.Cohen

end

/-! A Moore loop for the split commutator, with zero duration on
the fat wedge. This makes deletion strictly compatible with products. -/
noncomputable section
namespace Barratt.Cohen

namespace Shuffle
open Height LoopFam Reduced
open scoped unitInterval commutatorElement
attribute [local instance] Y_compact Y_t2 X_t2

def raw : LoopFam T X := MY.f.comp (q Y 4)

theorem raw_zero (x : T) (h : x ∈ wedge Y 4) : raw x = Path.refl X.pt :=
  (congrArg MY.f (q_base h)).trans MY.base

def sweep : LoopFam T X := raw.comp ⟨fun x => move Collar.mixed 4 (1,x),by fun_prop⟩

theorem sweep_cls : cls sweep = cls raw := by
  symm
  apply cls_of_homotopic
  refine ⟨{ toContinuousMap := raw.comp (move Collar.mixed 4)
            map_zero_left := fun x => congrArg raw (move_at _ x)
            map_one_left := fun _ => rfl }⟩

def dur := weight Collar.mixed 4

theorem sweep_null (x : T) (h : dur x ≠ 1) : sweep x = Path.refl X.pt := by
  obtain ⟨i,hi⟩ : ∃ i, Collar.mixed.cut (x i) ≠ 1 := by
    by_contra! e
    apply h
    change ∏ i, Collar.mixed.cut (x i) = 1
    exact Finset.prod_eq_one fun j _ => e j
  exact raw_zero (move Collar.mixed 4 (1,x)) ⟨i,Collar.mixed.final _ hi⟩

def run (x : T) : Run X where
  len := (dur x).val
  atTime t := sweep x (clip t)
  nonneg := (dur x).property.1
  start t ht := by rw [clip_lo ht,Path.source]
  stop t ht := by
    by_cases h : dur x = 1
    · rw [h] at ht
      rw [clip_hi ht,Path.target]
    · rw [sweep_null x h];rfl

theorem run_zero (x : T) (h : x ∈ wedge Y 4) : run x = 1 := by
  have e : dur x = 0 := weight_zero Collar.mixed h
  apply Run.ext
  · exact congrArg Subtype.val e
  · intro t
    change sweep x (clip t) = X.pt
    rw [sweep_null x (by rw [e];exact zero_ne_one)];rfl

theorem varies : Run.Varies run where
  len := dur.continuous.subtype_val
  travel := by
    change Continuous fun z : T × ℝ => sweep z.1 (clip z.2)
    fun_prop

theorem run_loops : Run.loops varies = sweep := by
  apply ContinuousMap.ext
  intro x
  apply Path.ext
  funext t
  change sweep x (clip (t.val*(dur x).val)) = sweep x t
  by_cases h : dur x = 1
  · rw [h,show ((1:I):ℝ) = 1 from rfl,mul_one,clip_val]
  · rw [sweep_null x h];rfl

def pick (a b c d : Fin 4) : C(T,T) :=
  ⟨fun x => ![x a,x b,x c,x d], by
    apply continuous_pi
    intro i
    fin_cases i <;> exact continuous_apply _⟩

theorem pick_letter (a b c d i : Fin 4) :
    pre (pick a b c d) X (F.letter i) = F.letter (![a,b,c,d] i) := by
  rw [← letter_cls,pre_cls]
  fin_cases i <;> rfl

theorem run_cls (a b c d : Fin 4) :
    cls (Run.loops (varies.comp (pick a b c d).continuous)) =
      M (F.letter a) (F.letter b) (F.letter c) (F.letter d) := by
  change cls ((Run.loops varies).comp (pick a b c d)) = _
  rw [run_loops,← pre_cls,sweep_cls]
  have e : cls raw = cls rawM := clean_cls Collar.mixed rawM rawM_zero
  rw [e,rawM_cls]
  simp only [M,map_commutatorElement,pick_letter]
  rfl

end Shuffle

end Barratt.Cohen

end
