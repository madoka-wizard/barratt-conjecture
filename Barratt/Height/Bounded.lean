import Barratt.Height.Support
import Barratt.Loops.Retrace
import Barratt.James.Power
import Mathlib.Topology.Maps.Proper.Basic

/-! Precomposition in loop families and the face system of a
Cartesian power of a suspension. -/
noncomputable section
namespace Barratt.Height

open LoopFam MulOpposite
open scoped unitInterval

variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {D A : Based}

theorem repr_cls [LocallyCompactSpace T] (x : G T D) : ∃ f : LoopFam T D, cls f = x := by
  obtain ⟨p,hp⟩ := Quotient.exists_rep (FundamentalGroup.toPath x.unop)
  let f : LoopFam T D :=
    ⟨fun y =>
      { toFun := fun t => p t y
        continuous_toFun := by fun_prop
        source' := congrArg (fun k : C(T,D.carrier) => k y) p.source
        target' := congrArg (fun k : C(T,D.carrier) => k y) p.target },
      by
        apply Path.continuous_uncurry_iff.mp
        change Continuous fun z : T × I => p z.2 z.1
        fun_prop⟩
  have e : track f = p := by apply Path.ext; rfl
  refine ⟨f,?_⟩
  unfold cls
  rw [e]
  exact congrArg (fun q => op (FundamentalGroup.fromPath q)) hp

def pre [LocallyCompactSpace T] (k : C(S,T)) (D : Based) : G T D →* G S D :=
  let v : G T D → G S D := fun x => cls ((repr_cls x).choose.comp k)
  have e (f : LoopFam T D) : v (cls f) = cls (f.comp k) :=
    cls_comp (repr_cls (cls f)).choose_spec k
  { toFun := v
    map_one' := e (unit T D)
    map_mul' := by
      intro x y
      obtain ⟨f,rfl⟩ := repr_cls x
      obtain ⟨g,rfl⟩ := repr_cls y
      rw [← cls_mul,e,e,e]
      exact cls_mul (f.comp k) (g.comp k) }

theorem pre_cls [LocallyCompactSpace T] (k : C(S,T)) (f : LoopFam T D) :
    pre k D (cls f) = cls (f.comp k) := cls_comp (repr_cls (cls f)).choose_spec k

theorem pre_power [LocallyCompactSpace T] (k : C(S,T)) (f : LoopFam T D)
    {r : ℕ} (h : cls f ^ r = 1) : cls (f.comp k) ^ r = 1 := by
  rw [← pre_cls,← map_pow,h,map_one]

abbrev Tups (A : Based) (m : ℕ) := Fin m → A.carrier

variable {m : ℕ}

def axis (A : Based) (i : Fin m) : Axis (Tups A m) A where
  get := ⟨fun x => x i,continuous_apply i⟩
  put := ⟨fun z => Function.update z.1 i z.2,continuous_fst.update i continuous_snd⟩
  same := fun x => Function.update_eq_self _ x
  read := fun _ _ => Function.update_self _ _ _

def frame [T2Space D.carrier] [LocallyCompactSpace A.sus.carrier]
    (c : PointCollar A.sus) (u : LoopFam A.sus.carrier D) (hu : u A.sus.pt = Path.refl D.pt)
    (m : ℕ) : Frame (Fin m) (G (Tups A.sus m) D) where
  face i := pre (axis A.sus i).drop D
  comm i x y hx hy := by
    obtain ⟨f,rfl⟩ := repr_cls x
    obtain ⟨g,rfl⟩ := repr_cls y
    rw [pre_cls] at hx hy
    exact (axis A.sus i).commute c f g hx hy
  letter i := cls (u.comp (axis A.sus i).get)
  zero i := by
    rw [pre_cls]
    let a := axis A.sus i
    have e : (u.comp a.get).comp a.drop = unit _ D :=
      ContinuousMap.ext fun x => (congrArg u (a.read x A.sus.pt)).trans hu
    exact congrArg cls e

theorem word_power [T2Space D.carrier] [LocallyCompactSpace A.sus.carrier]
    (c : PointCollar A.sus) (u : LoopFam A.sus.carrier D) (hu : u A.sus.pt = Path.refl D.pt)
    (hm : m ≤ 5) {r n : ℕ} (H : Bounds r n) (p : cls u ^ r = 1) (l : List (Fin m)) :
    (frame c u hu m).word l ^ n = 1 :=
  (frame c u hu m).power_word (by simpa using hm) H (fun j => pre_power (axis A.sus j).get u p) l

end Barratt.Height

end

/-! Canonical representatives and the exact-length strata in the
reduced product. -/
noncomputable section
namespace Barratt.Height

open Reduced
open scoped Classical

variable {A : Based} {m n : ℕ}

def red (A : Based) (l : List A.carrier) := l.filter (fun y => decide (y ≠ A.pt))

@[simp] theorem red_nil (A : Based) : red A [] = [] := rfl
@[simp] theorem red_pt (A : Based) (l : List A.carrier) : red A (A.pt :: l) = red A l := by
  simp [red]

theorem red_cons {x : A.carrier} (h : x ≠ A.pt) (l : List A.carrier) :
    red A (x :: l) = x :: red A l := by simp [red,h]

def normal (A : Based) : (J A).carrier → List A.carrier :=
  Quot.lift (red A) (by
    intro x y h
    cases h with
    | erase l r => simp [red])

theorem normal_word (A : Based) (l : List A.carrier) : normal A (word A l) = red A l := rfl

theorem word_red (A : Based) (l : List A.carrier) : word A (red A l) = word A l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : x = A.pt
    · subst x
      rw [red_pt,ih]
      exact (delete A [] l).symm
    rw [red_cons h]
    exact congrArg (word A [x] * ·) ih

theorem word_eq (A : Based) (l k : List A.carrier) :
    word A l = word A k ↔ red A l = red A k :=
  ⟨congrArg (normal A),fun h => (word_red A l).symm.trans
    ((congrArg (word A) h).trans (word_red A k))⟩

def size (A : Based) (w : (J A).carrier) : ℕ := (normal A w).length

theorem size_word (A : Based) (l : List A.carrier) : size A (word A l) ≤ l.length :=
  List.length_filter_le _ _

theorem size_eq (A : Based) (l : List A.carrier) :
    size A (word A l) = l.length ↔ A.pt ∉ l := by
  change (List.filter _ l).length = l.length ↔ _
  rw [List.length_filter_eq_length_iff]
  simp only [decide_eq_true_eq]
  exact ⟨fun h t => h _ t rfl, fun h a ha e => h (e ▸ ha)⟩

theorem of_size_eq (A : Based) {l : List A.carrier}
    (h : size A (word A l) = l.length) : red A l = l :=
  List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp h)

theorem short (A : Based) (w : (J A).carrier) :
    size A w ≤ m ↔ ∃ l : List A.carrier, l.length ≤ m ∧ word A l = w := by
  constructor
  · intro h
    exact ⟨normal A w,h,induction_word A w (word_red A)⟩
  · rintro ⟨l,h,rfl⟩
    exact (size_word A l).trans h

abbrev St (A : Based) (m : ℕ) := (stage A m).carrier

def sub (A : Based) (w : (J A).carrier) (h : size A w ≤ m) : St A m :=
  ⟨w,(short A w).mp h⟩

theorem size_le (w : St A m) : size A w.val ≤ m := (short A w.val).mpr w.property

def tup (A : Based) (m : ℕ) : C(Tups A m,(J A).carrier) :=
  ⟨fun x => word A (List.ofFn x),continuous_tuple A m⟩

def proj (A : Based) (m : ℕ) : C(Tups A m,St A m) :=
  ⟨fun x => ⟨tup A m x,List.ofFn x,(List.length_ofFn).le,rfl⟩,
    (tup A m).continuous.subtype_mk _⟩

theorem proj_val (x : Tups A m) : (proj A m x).val = tup A m x := rfl

theorem proj_surj (A : Based) (m : ℕ) : Function.Surjective (proj A m) := by
  intro w
  obtain ⟨l,h,hl⟩ := w.property
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h
  have P (j : ℕ) : word A (l ++ List.replicate j A.pt) = word A l := by
    induction j with
    | zero => simp
    | succ j ih => rw [List.replicate_succ,delete,ih]
  let k := l ++ List.replicate r A.pt
  have hk : k.length = m := by simp [k,hr]
  have E : ∃ v : List A.carrier, v.length = m ∧ word A v = w.val :=
    ⟨k,hk,(P r).trans hl⟩
  obtain ⟨v,hv,he⟩ := E
  suffices ∃ x : Tups A m, List.ofFn x = v by
    obtain ⟨x,hx⟩ := this
    exact ⟨x,Subtype.ext ((congrArg (word A) hx).trans he)⟩
  exact hv ▸ (show ∃ x : Tups A v.length, List.ofFn x = v from ⟨v.get,List.ofFn_get _⟩)

def wedge (A : Based) (m : ℕ) : Set (Tups A m) := {x | ∃ i, x i = A.pt}

theorem exact_size (x : Tups A m) : size A (tup A m x) = m ↔ x ∉ wedge A m := by
  change size A (word A (List.ofFn x)) = m ↔ ¬∃ i, x i = A.pt
  simpa only [List.length_ofFn,List.mem_ofFn] using size_eq A (List.ofFn x)

theorem small_iff (x : Tups A (m+1)) :
    size A (tup A (m+1) x) ≤ m ↔ x ∈ wedge A (m+1) := by
  have h := size_le (proj A (m+1) x)
  rw [proj_val] at h
  rw [← not_iff_not,← exact_size]
  omega

theorem exact_unique {x y : Tups A m} (h : tup A m x = tup A m y)
    (hx : size A (tup A m x) = m) : x = y := by
  have hy : size A (tup A m y) = (List.ofFn y).length := by rw [← h,hx,List.length_ofFn]
  have h' := (word_eq A _ _).mp (show word A (List.ofFn x) = word A (List.ofFn y) from h)
  rw [of_size_eq A (l := List.ofFn x) (by rw [List.length_ofFn]; exact hx),
    of_size_eq A (l := List.ofFn y) hy] at h'
  exact List.ofFn_injective h'

def inc (A : Based) {m n : ℕ} (h : m ≤ n) : C(St A m,St A n) :=
  ⟨fun w => sub A w.val ((size_le w).trans h),continuous_subtype_val.subtype_mk _⟩

end Barratt.Height

end

/-! A free nullhomotopy of a loop family on a power, constant on
the fat wedge, can be made relative to the entire fat wedge. -/
noncomputable section
namespace Barratt.Height

open LoopFam
open scoped unitInterval

variable {A D : Based} {m : ℕ} (c : PointCollar A)

def cutFace (i : Fin m) : Face (Tups A m) := (axis A i).face c

theorem on_cutFace (i j : Fin m) (x : Tups A m) (h : x j = A.pt) (s : I) :
    (cutFace c i).move (x,s) j = A.pt ∧ (cutFace c i).erase x j = A.pt := by
  change Function.update x i (c.move (x i,s)) j = A.pt ∧ Function.update x i A.pt j = A.pt
  by_cases e : j = i
  · subst j
    rw [Function.update_self,Function.update_self,c.fixed _ h,h]
    exact ⟨rfl,rfl⟩
  · simp [Function.update_of_ne e,h]

theorem cut_stable (i : Fin m) :
    (cutFace c i).Stable (wedge A m) ∧ ∀ x, (cutFace c i).erase x ∈ wedge A m := by
  refine ⟨⟨?_,?_⟩,fun x => ⟨i,Function.update_self _ _ _⟩⟩
  · rintro x ⟨j,h⟩ s
    exact ⟨j,(on_cutFace c i j x h s).1⟩
  · rintro x ⟨j,h⟩
    exact ⟨j,(on_cutFace c i j x h 1).2⟩

theorem strip (l : List (Fin m)) (f : LoopFam (Tups A m) D) (j : Fin m) (hj : j ∈ l)
    (x : Tups A m) (hx : x j = A.pt) :
    Face.seq (l.map (cutFace c)) f x = Path.refl D.pt := by
  induction l generalizing x with
  | nil => simp at hj
  | cons i l ih =>
    rw [List.map_cons,Face.seq]
    rcases List.mem_cons.mp hj with h|h
    · subst j
      exact (axis A i).at_point c _ _ hx
    · have h' := on_cutFace c i j x hx 1
      exact (cutFace c i).norm_base (ih h _ h'.1) (ih h _ h'.2)

include c in
theorem rel_wedge [LocallyCompactSpace A.carrier] {f g : LoopFam (Tups A m) D}
    (hf : ∀ x ∈ wedge A m, f x = Path.refl D.pt)
    (hg : ∀ x ∈ wedge A m, g x = Path.refl D.pt)
    (h : cls f = cls g) : f.HomotopicRel g (wedge A m) := by
  let l := List.ofFn (id : Fin m → Fin m)
  refine Face.rel_of_cls (l.map (cutFace c)) _ ?_ ?_ hf hg h
  · intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact cut_stable c i
  · rintro p x ⟨j,hj⟩
    exact strip c l p j (List.mem_ofFn.mpr ⟨j,rfl⟩) x hj

end Barratt.Height

end

/-! The finite stages with their actual subspace topology are compact
Hausdorff quotients. The proof uses the closed word relation on each
pair of powers. -/
noncomputable section
namespace Barratt.Height

open Reduced Set Topology

variable {A : Based} {m n : ℕ}

private theorem red_left {x : A.carrier} {l : List A.carrier} :
    red A (x :: l) = [] ↔ x = A.pt ∧ red A l = [] := by
  by_cases h : x = A.pt
  · simp [h]
  · simp [red_cons h,h]

private theorem red_pair {x y : A.carrier} {l k : List A.carrier} :
    red A (x :: l) = red A (y :: k) ↔
      (x = A.pt ∧ red A l = red A (y :: k)) ∨
      (y = A.pt ∧ red A (x :: l) = red A k) ∨ (x = y ∧ red A l = red A k) := by
  constructor
  · intro h
    by_cases hx : x = A.pt
    · exact .inl ⟨hx,by simpa [hx] using h⟩
    by_cases hy : y = A.pt
    · exact .inr (.inl ⟨hy,by simpa [hy] using h⟩)
    exact .inr (.inr (by simpa only [red_cons hx,red_cons hy,List.cons.injEq] using h))
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩)
    · rw [red_pt,h]
    · rw [red_pt,h]
    · by_cases hx : x = A.pt
      · simp [hx,h]
      rw [red_cons hx,red_cons hx,h]

variable [T2Space A.carrier]

private theorem closed_red {T : Type} [TopologicalSpace T] (A : Based) [T2Space A.carrier]
    (l k : List C(T,A.carrier)) :
    IsClosed {z | red A (l.map (· z)) = red A (k.map (· z))} := by
  induction l generalizing k with
  | nil =>
    induction k with
    | nil => simp
    | cons y k ih =>
      change IsClosed {z | [] = red A (y z :: k.map (· z))}
      simp_rw [eq_comm (a := ([] : List A.carrier)),red_left]
      simp only [List.map_nil,red_nil,eq_comm (a := ([] : List A.carrier))] at ih
      exact (isClosed_eq y.continuous continuous_const).inter ih
  | cons x l ih =>
    induction k with
    | nil =>
      change IsClosed {z | red A (x z :: l.map (· z)) = []}
      simp_rw [red_left]
      exact (isClosed_eq x.continuous continuous_const).inter (ih [])
    | cons y k hk =>
      simp only [List.map_cons]
      simp_rw [red_pair]
      exact ((isClosed_eq x.continuous continuous_const).inter (ih (y::k))).union
        (((isClosed_eq y.continuous continuous_const).inter hk).union
          ((isClosed_eq x.continuous y.continuous).inter (ih k)))

theorem closed_pair (A : Based) [T2Space A.carrier] (m n : ℕ) :
    IsClosed {p : Tups A m × Tups A n | tup A m p.1 = tup A n p.2} := by
  let l := List.ofFn (fun i : Fin m => (⟨fun p : Tups A m × Tups A n => p.1 i,
    by fun_prop⟩ : C(_,A.carrier)))
  let k := List.ofFn (fun i : Fin n => (⟨fun p : Tups A m × Tups A n => p.2 i,
    by fun_prop⟩ : C(_,A.carrier)))
  have h := closed_red A l k
  simp only [l,k,List.map_ofFn,Function.comp_def,ContinuousMap.coe_mk] at h
  change IsClosed {p : Tups A m × Tups A n | word A (List.ofFn p.1) = word A (List.ofFn p.2)}
  simp_rw [word_eq]
  exact h

theorem closed_iff (A : Based) (s : Set (J A).carrier) :
    IsClosed s ↔ ∀ m, IsClosed (tup A m ⁻¹' s) :=
  isClosed_coinduced.trans isClosed_sigma_iff

variable [CompactSpace A.carrier]

theorem closed_tup (A : Based) [CompactSpace A.carrier] [T2Space A.carrier] (m : ℕ) :
    IsClosedMap (tup A m) := by
  intro s hs
  rw [closed_iff]
  intro n
  have he : tup A n ⁻¹' (tup A m '' s) =
      Prod.snd '' ({p : Tups A m × Tups A n | tup A m p.1 = tup A n p.2} ∩ Prod.fst ⁻¹' s) := by
    ext y
    constructor
    · rintro ⟨x,hx,hxy⟩
      exact ⟨(x,y),⟨hxy,hx⟩,rfl⟩
    · rintro ⟨⟨x,z⟩,⟨hxy,hx⟩,rfl⟩
      exact ⟨x,hx,hxy⟩
  rw [he]
  exact isClosedMap_snd_of_compactSpace _ ((closed_pair A m n).inter (hs.preimage continuous_fst))

theorem closed_proj (A : Based) [CompactSpace A.carrier] [T2Space A.carrier] (m : ℕ) :
    IsClosedMap (proj A m) := by
  intro s hs
  have he : proj A m '' s = (incl A m).f ⁻¹' (tup A m '' s) := by
    ext y
    exact ⟨fun ⟨x,hx,hxy⟩ => ⟨x,hx,congrArg Subtype.val hxy⟩,
      fun ⟨x,hx,hxy⟩ => ⟨x,hx,Subtype.ext hxy⟩⟩
  rw [he]
  exact (closed_tup A m _ hs).preimage (incl A m).f.continuous

theorem proj_quot (A : Based) [CompactSpace A.carrier] [T2Space A.carrier] (m : ℕ) :
    IsQuotientMap (proj A m) :=
  (closed_proj A m).isQuotientMap (proj A m).continuous (proj_surj A m)

instance st_compact (A : Based) [CompactSpace A.carrier] (m : ℕ) : CompactSpace (St A m) :=
  (proj_surj A m).compactSpace (proj A m).continuous

instance st_t2 (A : Based) [CompactSpace A.carrier] [T2Space A.carrier] (m : ℕ) :
    T2Space (St A m) := by
  have hp : IsProperMap (proj A m) := by
    refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
      ⟨(proj A m).continuous,closed_proj A m,?_⟩
    intro w
    obtain ⟨x,rfl⟩ := proj_surj A m w
    have e : proj A m ⁻¹' {proj A m x} = {y | tup A m y = tup A m x} := by
      ext y
      change proj A m y = proj A m x ↔ _
      exact ⟨congrArg Subtype.val,fun h => Subtype.ext h⟩
    rw [e]
    exact ((closed_pair A m m).preimage (show Continuous (fun t : Tups A m => (t,x)) by
      fun_prop)).isCompact
  have hd : (Prod.map (proj A m) (proj A m)) '' diagonal (Tups A m) = diagonal (St A m) := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨⟨a,b⟩,hab,he⟩
      rw [← he]
      exact congrArg (proj A m) (show a = b from hab)
    · intro h
      change x = y at h
      subst y
      obtain ⟨a,rfl⟩ := proj_surj A m x
      exact ⟨(a,a),rfl,rfl⟩
  rw [t2_iff_isClosed_diagonal,← hd]
  exact (hp.prodMap hp).isClosedMap _ isClosed_diagonal

end Barratt.Height

end

/-! Compact parameter spaces see only finitely many stages of the
reduced product. This argument does not require the full product to
be metrizable or locally compact. -/
noncomputable section
namespace Barratt.Height

open Reduced Set Topology

variable {A : Based} [CompactSpace A.carrier] [T2Space A.carrier]

theorem closed_point (w : (J A).carrier) : IsClosed ({w} : Set (J A).carrier) := by
  refine induction_word A w ?_
  intro l
  have he : {word A l} = tup A l.length '' {l.get} := by
    rw [Set.image_singleton]
    exact congrArg singleton (congrArg (word A) (List.ofFn_get l).symm)
  rw [he]
  exact closed_tup A l.length _ isClosed_singleton

theorem bounded {T : Type} [TopologicalSpace T] [CompactSpace T]
    (f : C(T,(J A).carrier)) : ∃ n, ∀ t, size A (f t) ≤ n := by
  by_contra! h
  choose x hx using h
  let tail (n : ℕ) := {w | ∃ j, n ≤ j ∧ f (x j) = w}
  have c (n : ℕ) : IsClosed (tail n) := by
    rw [closed_iff]
    intro m
    have e : tup A m ⁻¹' tail n =
        ⋃ j ∈ Finset.Icc n m, tup A m ⁻¹' {f (x j)} := by
      ext y
      simp only [Set.mem_preimage,tail,Set.mem_setOf_eq,Set.mem_iUnion,Finset.mem_Icc,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨j,hj,hjy⟩
        have a := hx j
        rw [hjy] at a
        exact ⟨j,⟨hj,a.le.trans (size_le (proj A m y))⟩,hjy.symm⟩
      · rintro ⟨j,hj,hjy⟩
        exact ⟨j,hj.1,hjy.symm⟩
    rw [e]
    exact (Finset.Icc n m).finite_toSet.isClosed_biUnion (fun j _ =>
      (closed_point (f (x j))).preimage (tup A m).continuous)
  let t (j : ℕ) := f ⁻¹' tail j
  have d (i : ℕ) : t (i+1) ⊆ t i := by
    rintro z ⟨j,hj,hz⟩
    exact ⟨j,(Nat.le_succ i).trans hj,hz⟩
  have p (i : ℕ) : (t i).Nonempty := ⟨x i,i,le_rfl,rfl⟩
  have b (i : ℕ) : IsClosed (t i) := (c i).preimage f.continuous
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    t d p (b 0).isCompact b
  obtain ⟨j,hj,e⟩ := Set.mem_iInter.mp hy (size A (f y))
  have a := hx j
  rw [e] at a
  exact a.not_ge hj

theorem factor {T : Type} [TopologicalSpace T] [CompactSpace T]
    (f : C(T,(J A).carrier)) : ∃ n, ∃ g : C(T,St A n), ∀ t, (g t).val = f t := by
  obtain ⟨n,h⟩ := bounded f
  exact ⟨n,⟨fun t => sub A (f t) (h t),f.continuous.subtype_mk _⟩,fun _ => rfl⟩

end Barratt.Height

end
