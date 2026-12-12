import Barratt.Loops.Normalize
import Barratt.Topology.SlotCollar
import Barratt.Samelson.Bracket

/-! A coordinate of a product, its normalization, and commutation of
classes whose restrictions to the same suspended face vanish. -/
noncomputable section
namespace Barratt
open LoopFam
open scoped unitInterval

structure Axis (T : Type) [TopologicalSpace T] (A : Based) where
  get : C(T,A.carrier)
  put : C(T × A.carrier,T)
  same : ∀ x, put (x,get x) = x
  read : ∀ x y, get (put (x,y)) = y

namespace Axis
variable {T : Type} [TopologicalSpace T] {A D : Based}

def drop (a : Axis T A) : C(T,T) := ⟨fun x => a.put (x,A.pt),by fun_prop⟩

def face (a : Axis T A) (c : PointCollar A) : Face T where
  cut := c.cut.comp a.get
  move := ⟨fun z => a.put (z.1,c.move (a.get z.1,z.2)),by fun_prop⟩
  erase := a.drop
  start := by intro x; simp [c.start,a.same]
  final := by
    intro x h
    change a.put (x,c.move (a.get x,1)) = a.put (x,A.pt)
    rw [c.final _ h]
  zero := by
    intro x h
    apply c.zero
    exact (congrArg a.get h).symm.trans (a.read _ _)

theorem at_point (a : Axis T A) (c : PointCollar A)
    (f : LoopFam T D) (x : T) (h : a.get x = A.pt) :
    (a.face c).norm f x = Path.refl D.pt :=
  (a.face c).norm_at f x (by change a.put (x,A.pt) = x; rw [← h,a.same])

theorem cls_at (a : Axis T A) (c : PointCollar A)
    (f : LoopFam T D) (h : cls (f.comp a.drop) = 1) :
    cls ((a.face c).norm f) = cls f := by
  rw [Face.norm_cls]
  change cls f * (cls (f.comp a.drop))⁻¹ = cls f
  rw [h,inv_one,mul_one]

variable (a : Axis T A.sus)

def slide (l : Bool) : C(I × T,T) :=
  ⟨fun p => a.put (p.2,Overlap.move A l (a.get p.2) p.1),by fun_prop⟩

def last (l : Bool) : C(T,T) := ⟨fun x => a.slide l (1,x),by fun_prop⟩

theorem cls_last (f : LoopFam T D) (l : Bool) : cls f = cls (f.comp (a.last l)) := by
  apply cls_of_homotopic
  refine ⟨{ toFun := fun p => f (a.slide l p), continuous_toFun := by fun_prop,
            map_zero_left := ?_, map_one_left := fun _ => rfl }⟩
  intro x
  simp [slide,Overlap.move_start,a.same]

theorem commute [T2Space D.carrier] (c : PointCollar A.sus) (f g : LoopFam T D)
    (hf : cls (f.comp a.drop) = 1) (hg : cls (g.comp a.drop) = 1) :
    Commute (cls f) (cls g) := by
  rw [← a.cls_at c f hf,← a.cls_at c g hg,
      a.cls_last ((a.face c).norm f) true,a.cls_last ((a.face c).norm g) false]
  apply commute_separated
  intro x
  rcases Overlap.move_end A (a.get x) with h | h
  · left
    exact a.at_point c f (a.last true x) ((a.read _ _).trans h)
  · right
    exact a.at_point c g (a.last false x) ((a.read _ _).trans h)

end Axis
end Barratt

end

/-! Composition and descent rules for normalization. -/
noncomputable section
namespace Barratt.Face
open LoopFam
open scoped unitInterval

variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {D E : Based}

def seq : List (Face T) → LoopFam T D → LoopFam T D
  | [], f => f
  | e :: l, f => e.norm (seq l f)

theorem seq_push (u : D.Map E) (l : List (Face T)) (f : LoopFam T D) :
    seq l (push u f) = push u (seq l f) := by
  induction l with
  | nil => rfl
  | cons e l ih => rw [seq,ih,norm_push,seq]

theorem seq_continuous [LocallyCompactSpace T] (l : List (Face T)) :
    Continuous (seq (D := D) l) := by
  induction l with
  | nil => exact continuous_id
  | cons e l ih => exact e.continuous_norm.comp ih

theorem seq_cls [LocallyCompactSpace T] (l : List (Face T)) (f : LoopFam T D)
    (h : ∀ e ∈ l, cls (f.comp e.erase) = 1) : cls (seq l f) = cls f := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have he := ih (fun d hd => h d (.tail _ hd))
    rw [seq,norm_cls,cls_comp he,he,h e (.head _),inv_one,mul_one]

theorem seq_base (l : List (Face T)) (W : Set T) (hs : ∀ e ∈ l, e.Stable W)
    (f : LoopFam T D) (hf : ∀ x ∈ W, f x = Path.refl D.pt) :
    ∀ x ∈ W, seq l f x = Path.refl D.pt := by
  induction l with
  | nil => exact hf
  | cons e l ih =>
    intro x hx
    have a := hs e (.head _)
    have b := ih (fun d hd => hs d (.tail _ hd))
    exact e.norm_base (b _ (a.1 _ hx 1)) (b _ (a.2 _ hx))

theorem seq_rel (l : List (Face T)) (W : Set T)
    (hw : ∀ e ∈ l, e.Stable W ∧ ∀ x, e.erase x ∈ W)
    (f : LoopFam T D) (hf : ∀ x ∈ W, f x = Path.refl D.pt) :
    (seq l f).HomotopicRel f W := by
  induction l with
  | nil => exact ContinuousMap.HomotopicRel.refl f
  | cons e l ih =>
    have a := hw e (.head _)
    have b := fun d (hd : d ∈ l) => hw d (.tail _ hd)
    exact (e.norm_preserves (seq l f) W a.1 (seq_base l W
      (fun d hd => (b d hd).1) f hf) a.2).trans (ih b)

theorem seq_homotopy [LocallyCompactSpace T] (l : List (Face T)) (W : Set T)
    (hw : ∀ f : LoopFam T D, ∀ x ∈ W, seq l f x = Path.refl D.pt)
    {f g : LoopFam T D} (h : f.Homotopic g) :
    (seq l f).HomotopicRel (seq l g) W := by
  obtain ⟨H⟩ := h
  let k := H.toContinuousMap.curry
  let F : C(I,LoopFam T D) := ⟨fun t => seq l (k t),(seq_continuous l).comp k.continuous⟩
  have h₀ : k 0 = f := ContinuousMap.ext H.apply_zero
  have h₁ : k 1 = g := ContinuousMap.ext H.apply_one
  refine ⟨{ toFun := F.uncurry
            continuous_toFun := F.uncurry.continuous
            map_zero_left := fun x => congrArg (fun w => seq l w x) h₀
            map_one_left := fun x => congrArg (fun w => seq l w x) h₁
            prop' := fun t x hx => (hw (k t) x hx).trans (hw f x hx).symm }⟩

theorem rel_of_cls [LocallyCompactSpace T] (l : List (Face T)) (W : Set T)
    (hs : ∀ e ∈ l, e.Stable W ∧ ∀ x, e.erase x ∈ W)
    (hw : ∀ f : LoopFam T D, ∀ x ∈ W, seq l f x = Path.refl D.pt)
    {f g : LoopFam T D} (hf : ∀ x ∈ W, f x = Path.refl D.pt)
    (hg : ∀ x ∈ W, g x = Path.refl D.pt) (h : cls f = cls g) :
    f.HomotopicRel g W :=
  (seq_rel l W hs f hf).symm.trans
    ((seq_homotopy l W hw (homotopic_of_cls h)).trans (seq_rel l W hs g hg))

end Barratt.Face

end

/-! The four normalization operations in the order fourth through first. -/
noncomputable section
namespace Barratt.FourFaces
open Slot Samelson Balanced Collar LoopFam
open scoped unitInterval

def first (D : Based) : Axis (P D) D where
  get := ⟨fun x => x.1,by fun_prop⟩
  put := ⟨fun p => (p.2,p.1.2.1,p.1.2.2.1,p.1.2.2.2),by fun_prop⟩
  same := fun _ => rfl
  read := fun _ _ => rfl

def second (D : Based) : Axis (P D) A where
  get := ⟨fun x => x.2.1,by fun_prop⟩
  put := ⟨fun p => (p.1.1,p.2,p.1.2.2.1,p.1.2.2.2),by fun_prop⟩
  same := fun _ => rfl
  read := fun _ _ => rfl

def third (D : Based) : Axis (P D) A where
  get := ⟨fun x => x.2.2.1,by fun_prop⟩
  put := ⟨fun p => (p.1.1,p.1.2.1,p.2,p.1.2.2.2),by fun_prop⟩
  same := fun _ => rfl
  read := fun _ _ => rfl

def fourth (D : Based) : Axis (P D) A where
  get := ⟨fun x => x.2.2.2,by fun_prop⟩
  put := ⟨fun p => (p.1.1,p.1.2.1,p.1.2.2.1,p.2),by fun_prop⟩
  same := fun _ => rfl
  read := fun _ _ => rfl

variable {D E : Based} (c : PointCollar D)

def faces : List (Face (P D)) :=
  [(first D).face c,(second D).face slot,(third D).face slot,(fourth D).face slot]

def W (D : Based) : Set (P D) := {x | wedge x}

def normalize (f : LoopFam (P D) E) := Face.seq (faces c) f

theorem on_wedge (f : LoopFam (P D) E) : ∀ x ∈ W D, normalize c f x = Path.refl E.pt := by
  intro x hx
  unfold normalize faces
  simp only [Face.seq]
  rcases hx with h|h|h|h
  · exact (first D).at_point c _ _ h
  · apply Face.norm_base
    all_goals exact (second D).at_point slot _ _ h
  · apply Face.norm_base
    all_goals apply Face.norm_base
    all_goals exact (third D).at_point slot _ _ h
  · apply Face.norm_base
    all_goals apply Face.norm_base
    all_goals apply Face.norm_base
    all_goals exact (fourth D).at_point slot _ _ h

theorem stable : ∀ e ∈ faces c, e.Stable (W D) ∧ ∀ x, e.erase x ∈ W D := by
  intro e he
  simp only [faces,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · refine ⟨⟨?_,fun _ _ => .inl rfl⟩,fun _ => .inl rfl⟩
    intro x h t
    rcases h with h | h | h | h
    · exact .inl ((c.fixed _ h _).trans h)
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  · refine ⟨⟨?_,fun _ _ => .inr (.inl rfl)⟩,fun _ => .inr (.inl rfl)⟩
    intro x h t
    rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl ((slot.fixed _ h _).trans h))
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  · refine ⟨⟨?_,fun _ _ => .inr (.inr (.inl rfl))⟩,fun _ => .inr (.inr (.inl rfl))⟩
    intro x h t
    rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ((slot.fixed _ h _).trans h)))
    · exact .inr (.inr (.inr h))
  · refine ⟨⟨?_,fun _ _ => .inr (.inr (.inr rfl))⟩,fun _ => .inr (.inr (.inr rfl))⟩
    intro x h t
    rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ((slot.fixed _ h _).trans h)))

def insert : C(P A,P Y) := ⟨fun x => (inc.f x.1,x.2),by fun_prop⟩

private theorem first_insert :
    ((first A).face slot).Respects ((first Y).face mixed) insert where
  cut x := respects_inc.cut x.1
  move x t := Prod.ext (respects_inc.move x.1 t) rfl
  erase _ := Prod.ext inc.base.symm rfl

theorem normalize_insert (f : LoopFam (P Y) E) :
    (normalize mixed f).comp insert = normalize slot (f.comp insert) := by
  have b : ((second A).face slot).Respects ((second Y).face slot) insert :=
    ⟨fun _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
  have d : ((third A).face slot).Respects ((third Y).face slot) insert :=
    ⟨fun _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
  have e : ((fourth A).face slot).Respects ((fourth Y).face slot) insert :=
    ⟨fun _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
  unfold normalize faces
  simp only [Face.seq]
  rw [Face.norm_comp _ first_insert,Face.norm_comp _ b,Face.norm_comp _ d,Face.norm_comp _ e]

theorem normalize_push {F : Based} (u : E.Map F) (f : LoopFam (P D) E) :
    normalize c (push u f) = push u (normalize c f) :=
  Face.seq_push u _ f

attribute [local instance] A_compact A_t2 Y_compact Y_t2

theorem cls_normalize (f : LoopFam (P A) E)
    (a : cls (f.comp (first A).drop) = 1) (b : cls (f.comp (second A).drop) = 1)
    (d : cls (f.comp (third A).drop) = 1) (e : cls (f.comp (fourth A).drop) = 1) :
    cls (normalize slot f) = cls f := by
  apply Face.seq_cls
  intro i hi
  simp only [faces,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact a
  · exact b
  · exact d
  · exact e

theorem rel {f g : LoopFam (P A) E} (hf : ∀ x ∈ W A, f x = Path.refl E.pt)
    (hg : ∀ x ∈ W A, g x = Path.refl E.pt) (h : cls f = cls g) :
    f.HomotopicRel g (W A) :=
  Face.rel_of_cls (faces slot) (W A) (stable slot) (on_wedge slot) hf hg h

end Barratt.FourFaces

end

/-! Four-letter Cohen relations in actual loop families, obtained from
the vanishing of restrictions on a common suspension coordinate. -/
noncomputable section
namespace Barratt.LoopFam
open Slot Samelson FourFaces
open scoped commutatorElement unitInterval

variable {E T' : Based} {T S : Type} [TopologicalSpace T] [TopologicalSpace S]

def comm (f g : LoopFam T E) : LoopFam T E := mul (mul f g) (inv (mul g f))

def left (a b c d : LoopFam T E) := comm (comm (comm a b) c) d
def splitPair (a b c d : LoopFam T E) := comm (comm a b) (comm c d)

theorem comm_base {f g : LoopFam T E} {x : T} (hf : f x = Path.refl E.pt)
    (hg : g x = Path.refl E.pt) : comm f g x = Path.refl E.pt :=
  mul_base (mul_base hf hg) (inv_base (mul_base hg hf))

@[simp] theorem comm_cls (f g : LoopFam T E) : cls (comm f g) = ⁅cls f,cls g⁆ := by
  simp [comm,commutatorElement_def,mul_assoc]

theorem left_cls (a b c d : LoopFam T E) :
    cls (left a b c d) = Cohen.L (cls a) (cls b) (cls c) (cls d) := by
  simp [left,Cohen.L]

theorem splitPair_cls (a b c d : LoopFam T E) :
    cls (splitPair a b c d) = Cohen.M (cls a) (cls b) (cls c) (cls d) := by
  simp [splitPair,Cohen.M]

theorem comm_comp (f g : LoopFam T E) (k : C(S,T)) :
    (comm f g).comp k = comm (f.comp k) (g.comp k) := rfl

theorem push_comm (u : E.Map T') (f g : LoopFam T E) :
    push u (comm f g) = comm (push u f) (push u g) := by
  simp only [comm,push_mul,push_inv]

theorem push_left (u : E.Map T') (a b c d : LoopFam T E) :
    push u (left a b c d) = left (push u a) (push u b) (push u c) (push u d) := by
  simp only [left,push_comm]

theorem push_comp (u : E.Map T') (f : LoopFam T E) (k : C(S,T)) :
    push u (f.comp k) = (push u f).comp k := rfl

theorem cls_on_drop (z : Axis T A) (u : A.Map (loops E)) :
    cls ((show LoopFam T E from u.f.comp z.get).comp z.drop) = 1 := by
  have he : (u.f.comp z.get).comp z.drop = unit T E :=
    ContinuousMap.ext fun x => (congrArg u.f (z.read x A.pt)).trans u.base
  rw [he,cls_unit]

abbrev letter {D : Based} (u : D.Map (loops E)) (z : Axis T D) : LoopFam T E :=
  u.f.comp z.get

variable (u : A.Map (loops E))

abbrev a := letter u (first A)
abbrev b := letter u (second A)
abbrev c := letter u (third A)
abbrev d := letter u (fourth A)

theorem drop_a : cls ((a u).comp (first A).drop) = 1 := cls_on_drop (first A) u
theorem drop_b : cls ((b u).comp (second A).drop) = 1 := cls_on_drop (second A) u
theorem drop_c : cls ((c u).comp (third A).drop) = 1 := cls_on_drop (third A) u
theorem drop_d : cls ((d u).comp (fourth A).drop) = 1 := cls_on_drop (fourth A) u

theorem relations [T2Space E.carrier] :
    Cohen.Relations (cls (a u)) (cls (b u)) (cls (c u)) (cls (d u)) := by
  let ab := comm (a u) (b u)
  let cd := comm (c u) (d u)
  let abc := comm ab (c u)
  let abd := comm ab (d u)
  let abcd := comm abc (d u)
  let abdc := comm abd (c u)
  have hc (z : Axis (P A) A) (f g : LoopFam (P A) E)
      (hf : cls (f.comp z.drop) = 1) (hg : cls (g.comp z.drop) = 1) :
      Commute (cls f) (cls g) :=
    Axis.commute (A := desusp) z Collar.slot f g hf hg
  have r₁ := hc (first A) ab abd
  have r₂ := hc (first A) abd abdc
  have r₃ := hc (first A) abc abdc
  have r₄ := hc (first A) abd abcd
  have r₅ := hc (first A) abd abc
  have r₆ := hc (third A) cd abcd
  have r₇ := hc (third A) cd abc
  have r₈ := hc (fourth A) cd abd
  have r₉ := hc (first A) abcd abdc
  simp only [abcd,abdc,abc,abd,ab,cd,comm_comp,comm_cls,drop_a,drop_c,drop_d]
    at r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉
  simp at r₁ r₂ r₃ r₄ r₅ r₆ r₇ r₈ r₉
  exact ⟨r₁,r₂,r₃,r₄,r₅,r₆,r₇,r₈,r₉⟩

end Barratt.LoopFam

end

/-! A commutator with a stationary second letter contracts relative to
the locus where the first letter is stationary too. -/
noncomputable section
namespace Barratt.LoopFam
open scoped unitInterval
open Set Set.Icc unitInterval

variable {T : Type} [TopologicalSpace T] {D : Based}

theorem unit_mul_rel (f : LoopFam T D) (S : Set T) (h : ∀ x ∈ S, f x = Path.refl D.pt) :
    (mul (unit T D) f).HomotopicRel f S := by
  let L : I × T → Path D.pt D.pt := fun p =>
    { toFun := fun t => f p.2 (convexComb (late t) t p.1)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  refine ⟨{ toFun := L, continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_,
            prop' := ?_ }⟩
  · apply Path.continuous_uncurry_iff.mp
    change Continuous fun p : (I × T) × I => f p.1.2 (convexComb (late p.2) p.2 p.1.1)
    fun_prop
  · intro x
    apply Path.ext
    funext t
    change f x (convexComb (late t) t 0) = ((Path.refl D.pt).trans (f x)) t
    rw [convexComb_zero,trans_left]
  · intro x
    apply Path.ext
    funext t
    change f x (convexComb (late t) t 1) = f x t
    rw [convexComb_one]
  · intro s x hx
    apply Path.ext
    funext t
    change f x (convexComb (late t) t s) = ((Path.refl D.pt).trans (f x)) t
    rw [trans_left,h _ hx]
    rfl

theorem retrace (f : LoopFam T D) (S : Set T) (h : ∀ x ∈ S, f x = Path.refl D.pt) :
    (mul f (inv f)).HomotopicRel (unit T D) S := by
  let k : C(I × T,I) := ⟨fun p => σ p.1,by fun_prop⟩
  let g : LoopFam (I × T) D := ⟨fun p => f p.2,by fun_prop⟩
  refine ⟨{ toFun := fun p => splice (g p) (g p) (k p) rfl
            continuous_toFun := continuous_splice g g k (fun _ => rfl)
            map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
  · intro x
    change splice (f x) (f x) (σ 0) rfl = (f x).trans (f x).symm
    rw [symm_zero,splice_one]
  · intro x
    change splice (f x) (f x) (σ 1) rfl = Path.refl D.pt
    rw [symm_one,splice_zero]
  · intro s x hx
    change splice (f x) (f x) (σ s) rfl = (f x).trans (f x).symm
    rw [h _ hx,splice_const]
    exact (mul_base (f := unit T D) (g := unit T D) (x := x) rfl rfl).symm

theorem comm_unit_rel (f : LoopFam T D) (S : Set T) (h : ∀ x ∈ S, f x = Path.refl D.pt) :
    (comm f (unit T D)).HomotopicRel (unit T D) S := by
  obtain ⟨A⟩ := mul_unit_rel f S h
  obtain ⟨B⟩ := unit_mul_rel f S h
  refine ContinuousMap.HomotopicRel.trans ?_ (retrace f S h)
  let a : LoopFam (I × T) D := A.toContinuousMap
  let b : LoopFam (I × T) D := B.toContinuousMap
  refine ⟨{ toFun := mul a (inv b)
            continuous_toFun := (mul a (inv b)).continuous
            map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
  · intro x
    change (A (0,x)).trans (B (0,x)).symm = _
    rw [A.apply_zero,B.apply_zero]
    rfl
  · intro x
    change (A (1,x)).trans (B (1,x)).symm = _
    rw [A.apply_one,B.apply_one]
    rfl
  · intro s x hx
    change (A (s,x)).trans (B (s,x)).symm = _
    rw [A.eq_fst s hx,B.eq_fst s hx]
    rfl

end Barratt.LoopFam

end
