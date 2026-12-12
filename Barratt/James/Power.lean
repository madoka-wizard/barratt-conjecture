import Barratt.James.JamesSpace
import Barratt.James.Coefficient
import Barratt.Topology.Induced
import Barratt.Geometry.DeltaCell

/-!
# Stages and powers in the James construction

The stages have their subspace topology. Multiplication is concatenation
modulo base-point deletion. Continuity of the power map on the full James
space follows directly from its formula on finite Cartesian powers.
-/

noncomputable section
namespace Barratt.Reduced

def stage (A : Based) (k : Nat) : Based where
  carrier := {x : (J A).carrier // ∃ xs : List A.carrier, xs.length ≤ k ∧ word A xs = x}
  pt := ⟨(J A).pt, [], Nat.zero_le k, rfl⟩

def incl (A : Based) (k : Nat) : (stage A k).Map (J A) where
  f := ⟨Subtype.val, continuous_subtype_val⟩
  base := rfl

theorem range_incl (A : Based) (k : Nat) (x : (J A).carrier) :
    x ∈ Set.range (incl A k).f ↔ ∃ xs : List A.carrier, xs.length ≤ k ∧ word A xs = x :=
  ⟨fun ⟨y,h⟩ => h ▸ y.property, fun h => ⟨⟨x,h⟩, rfl⟩⟩

private def prepend (A : Based) (xs : List A.carrier) : (J A).carrier → (J A).carrier :=
  Quot.lift (fun ys => word A (xs ++ ys)) (by
    intro a b h
    cases h with
    | erase l r =>
      rw [← List.append_assoc, ← List.append_assoc]
      exact delete A _ _)

def concat (A : Based) (x y : (J A).carrier) : (J A).carrier :=
  Quot.lift (fun xs => prepend A xs y) (by
    intro a b h
    cases h with
    | erase l r =>
      refine induction_word A y ?_
      intro ys
      change word A ((l ++ A.pt :: r) ++ ys) = word A ((l ++ r) ++ ys)
      rw [List.append_assoc, List.append_assoc, List.cons_append]
      exact delete A _ _) x

theorem concat_word (A : Based) (xs ys : List A.carrier) :
    concat A (word A xs) (word A ys) = word A (xs ++ ys) := rfl

instance (A : Based) : Monoid (J A).carrier where
  one := (J A).pt
  mul := concat A
  one_mul x := induction_word A x (fun _ => rfl)
  mul_one x := by
    refine induction_word A x ?_
    intro xs
    exact congrArg (word A) (List.append_nil xs)
  mul_assoc x y z := by
    refine induction_word A x ?_
    intro xs
    refine induction_word A y ?_
    intro ys
    refine induction_word A z ?_
    intro zs
    exact congrArg (word A) (List.append_assoc xs ys zs)

theorem word_mul (A : Based) (xs ys : List A.carrier) :
    word A xs * word A ys = word A (xs ++ ys) := rfl

def copies {α : Type} (xs : List α) : Nat → List α
  | 0 => []
  | k+1 => copies xs k ++ xs

theorem copies_map {α β : Type} (f : α → β) (xs : List α) (k : Nat) :
    copies (xs.map f) k = (copies xs k).map f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [copies, copies, ih, List.map_append]

theorem word_pow (A : Based) (xs : List A.carrier) (k : Nat) :
    (word A xs) ^ k = word A (copies xs k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih, word_mul, copies]

theorem continuous_power (A : Based) (k : Nat) :
    Continuous (fun x : (J A).carrier => x ^ k) := by
  rw [continuous_iff A]
  intro n
  have he (x : Fin n → A.carrier) :
      copies (List.ofFn x) k = (copies (List.ofFn (id : Fin n → Fin n)) k).map x := by
    simpa only [List.map_ofFn, Function.comp_id] using copies_map x (List.ofFn id) k
  simp_rw [word_pow, he]
  exact continuous_family A (copies (List.ofFn (id : Fin n → Fin n)) k)
    (fun i (x : Fin n → A.carrier) => x i) continuous_apply

def power (A : Based) (k : Nat) : (J A).Map (J A) where
  f := ⟨fun x => x ^ k, continuous_power A k⟩
  base := one_pow k

theorem power_word (A : Based) (k : Nat) (xs : List A.carrier) :
    (power A k).f (word A xs) = word A (copies xs k) := word_pow A xs k

end Barratt.Reduced

end

section

/-!
# Lexicographic James–Hopf pairs

Each letter contributes the list of its pairs with later letters, in order.
The map on words respects deletion because pairs containing a basepoint
collapse in the smash product. This argument applies in every word length.
-/

namespace Barratt.Reduced

def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x,y)) ++ pairs xs

theorem pairs_map {α β : Type} (f : α → β) (xs : List α) :
    pairs (xs.map f) = (pairs xs).map (Prod.map f f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, pairs, ih, List.map_append, List.map_map]
    rfl

theorem pairs_length {α : Type} (xs : List α) :
    2 * (pairs xs).length = xs.length * (xs.length - 1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [pairs, List.length_append, List.length_map, List.length_cons,
      Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.one_mul, ih]
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [List.length_cons, Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one]
      omega

theorem pairs_four {α : Type} (a b c d : α) :
    pairs [a,b,c,d] = [(a,b),(a,c),(a,d),(b,c),(b,d),(c,d)] := rfl

/-- Take pairs a second time for the second James projection and keep
those with no repeated input. Here the letters are position indices. -/
def disjointPairs (xs : List Nat) : List (List Nat) :=
  (pairs (pairs xs)).filterMap fun ((i,j),(k,l)) =>
    if [i,j,k,l].Nodup then some [i,j,k,l] else none

theorem disjoint_four : disjointPairs (List.range 4) = James.pairings := by decide

/-- Agreement with the coefficient test in the finite calculation.
Only the cohomological rule discarding repeated inputs is needed to
pass from all ordered pairs of pairs to this count. -/
def pairProject (w : James.Word) : Int :=
  let indices := disjointPairs (List.range 4)
  let wanted := [James.Letter.c, .d, .a, .b]
  ((indices.filter fun pos =>
    pos.filterMap (fun i => (James.letters w)[i]?) == wanted).length : Nat)

theorem project_eq : pairProject = James.project := by
  funext w
  unfold pairProject
  rw [disjoint_four]
  rfl

private theorem delete_row {α β γ : Type} (star : β) (read : List β → γ)
    (erase : ∀ l r, read (l ++ star :: r) = read (l ++ r))
    (l r : List β) (ys : List α) :
    read (l ++ (ys.map (fun _ => star) ++ r)) = read (l ++ r) := by
  induction ys with
  | nil => rfl
  | cons y ys ih => rw [List.map_cons, List.cons_append, erase, ih]

private theorem erase_pairs {α β γ : Type} (pt : α) (star : β) (p : α → α → β)
    (left : ∀ a, p pt a = star) (right : ∀ a, p a pt = star)
    (read : List β → γ) (erase : ∀ l r, read (l ++ star :: r) = read (l ++ r))
    (xs ys : List α) (l : List β) :
    read (l ++ (pairs (xs ++ pt :: ys)).map (fun q => p q.1 q.2)) =
    read (l ++ (pairs (xs ++ ys)).map (fun q => p q.1 q.2)) := by
  induction xs generalizing l with
  | nil =>
    simp only [List.nil_append, pairs, List.map_append, List.map_map,
      Function.comp_def, left]
    exact delete_row star read erase l _ ys
  | cons x xs ih =>
    let tail := (pairs (xs ++ pt :: ys)).map (fun q => p q.1 q.2)
    calc
      _ = read ((l ++ xs.map (p x)) ++ star :: (ys.map (p x) ++ tail)) := by
        simp only [List.cons_append, pairs, List.map_append, List.map_cons,
          List.map_map, Function.comp_def, right, List.append_assoc, tail]
      _ = read ((l ++ xs.map (p x)) ++ (ys.map (p x) ++ tail)) := erase _ _
      _ = _ := by
        simpa only [List.cons_append, pairs, List.map_append, List.map_map,
          Function.comp_def, List.append_assoc, tail] using ih (l ++ xs.map (p x) ++ ys.map (p x))

/-- Inserting a basepoint anywhere does not alter the reduced word in
the smash square, even though it lengthens the unreduced list of pairs. -/
theorem pairs_delete (A : Based) (xs ys : List A.carrier) :
    word (A.smash A) ((pairs (xs ++ A.pt :: ys)).map (fun q => pair A q.1 q.2)) =
    word (A.smash A) ((pairs (xs ++ ys)).map (fun q => pair A q.1 q.2)) := by
  exact erase_pairs A.pt (A.smash A).pt (pair A) (pair_left A) (pair_right A)
    (word (A.smash A)) (delete (A.smash A)) xs ys []

end Barratt.Reduced

end

/-!
# The lexicographic second James–Hopf map

On each finite Cartesian power, the index list for the output is fixed
before the input letters are chosen. This gives continuity by coordinate
projections. Descent to the reduced product uses the deletion theorem.
-/

noncomputable section
namespace Barratt.Reduced

theorem continuous_hopf (A : Based) (n : Nat) :
    Continuous (fun x : Fin n → A.carrier =>
      word (A.smash A) ((pairs (List.ofFn x)).map fun p => pair A p.1 p.2)) := by
  have indices (x : Fin n → A.carrier) :
      pairs (List.ofFn x) = (pairs (List.ofFn (id : Fin n → Fin n))).map (Prod.map x x) := by
    simpa only [List.map_ofFn, Function.comp_id] using pairs_map x (List.ofFn id)
  simp_rw [indices, List.map_map]
  exact continuous_family (A.smash A) (pairs (List.ofFn (id : Fin n → Fin n)))
    (fun ij (x : Fin n → A.carrier) => pair A (x ij.1) (x ij.2))
    (fun ij => by
      have h : Continuous (fun x : Fin n → A.carrier => (x ij.1, x ij.2)) := by fun_prop
      exact (continuous_pair A).comp h)

def hopf (A : Based) : (J A).Map (J (A.smash A)) :=
  lift A (J (A.smash A))
    (fun xs => word (A.smash A) ((pairs xs).map fun p => pair A p.1 p.2))
    rfl (pairs_delete A) (continuous_hopf A)

theorem hopf_word (A : Based) (xs : List A.carrier) :
    (hopf A).f (word A xs) =
      word (A.smash A) ((pairs xs).map fun p => pair A p.1 p.2) := rfl

theorem hopf_singleton (A : Based) (a : A.carrier) :
    (hopf A).f (word A [a]) = (J (A.smash A)).pt := rfl

theorem hopf_two (A : Based) (a b : A.carrier) :
    (hopf A).f (word A [a,b]) = word (A.smash A) [pair A a b] := rfl

end Barratt.Reduced

end

/-! The two-letter projection and its compatibility with pinching both
letters are maps of actual topological spaces. In particular the first
projection on the bottom sphere can be computed after the Moore pinch. -/
noncomputable section
namespace Barratt

open CubeMap Sphere
open Reduced (J hopf word pair pairs)

abbrev Group101 (A : Based) := HomotopyGroup I101 A.carrier A.pt
abbrev JGroup := Group101 (J Y)
abbrev Domain := moore dir 3
abbrev MooreMap := Based.Map Domain (J Y)
abbrev SphereMap := Rep (Fin 102) X

def restrictBottom {A : Based} (F : Based.Map Domain A) : Rep I101 A :=
  post F (post (lower dir 3) universal)

theorem restrict_extension {A : Based} {g : Rep I101 A} (e : Extension dir 3 g) :
    restrictBottom e.map = g :=
  GenLoop.ext _ _ fun y => e.onBottom (universal y)

def firstPairMap : (J Y).Map (J W) :=
  Based.thenMap (hopf Y) (Reduced.map rightPinch)

def jamesMap (f : MooreMap) : Domain.Map (J W) := Based.thenMap f firstPairMap

/-- Pinching the first letter *after* forming the right-pinched pairs
gives exactly the pairs of the pinched word. This is a pointwise equality. -/
theorem pinch_pairs (z : (J Y).carrier) :
    (Reduced.map leftPinch).f (firstPairMap.f z) =
    (hopf TopA).f ((Reduced.map q).f z) := by
  refine Reduced.induction_word Y z ?_
  intro xs
  change (Reduced.map leftPinch).f ((Reduced.map rightPinch).f ((hopf Y).f (word Y xs))) = _
  rw [Reduced.hopf_word, Reduced.map_word, Reduced.map_word, Reduced.map_word,
      Reduced.hopf_word, Reduced.pairs_map]
  simp only [List.map_map]
  rfl

def jq : JGroup →* Group101 (J TopA) := induced I101 (Reduced.map q)

def both (g : Domain.Map (J W)) : Group101 (J (TopA.smash TopA)) :=
  cl (post (Reduced.map leftPinch) (restrictBottom g))

theorem both_eq (f : MooreMap) :
    both (jamesMap f) = induced I101 (hopf TopA) (jq (cl (restrictBottom f))) := by
  change cl _ = cl (post (hopf TopA) (post (Reduced.map q) (restrictBottom f)))
  apply congrArg cl
  exact GenLoop.ext _ _ fun y => pinch_pairs (restrictBottom f y)

theorem both_null (f : MooreMap) (hf : jq (cl (restrictBottom f)) = 1) :
    both (jamesMap f) = 1 := by rw [both_eq, hf, map_one]

end Barratt

end

/-!
# Powers on the James space and on its homotopy groups

The final topology is sufficient for multiplying continuous families of
words over a locally compact parameter space, when A is locally compact.
This covers both cubes and homotopies of cubes. The interchange argument
then identifies pointwise multiplication of cubes with the group law.
-/

noncomputable section
namespace Barratt.Reduced

open Sphere CubeMap
open scoped unitInterval

variable {T : Type} [TopologicalSpace T] [LocallyCompactSpace T]

theorem continuous_product (A : Based) (f : (J A).carrier × T → (J A).carrier)
    (h : ∀ n : Nat, Continuous (fun x : (Fin n → A.carrier) × T =>
      f (word A (List.ofFn x.1), x.2))) : Continuous f := by
  have hx (x : (J A).carrier) : Continuous (fun t => f (x,t)) := by
    refine induction_word A x ?_
    intro xs
    have hc := (h xs.length).comp
      (show Continuous (fun t : T => (xs.get,t)) from continuous_const.prodMk continuous_id)
    simpa only [Function.comp_def, List.ofFn_get] using hc
  let g : (J A).carrier → C(T, (J A).carrier) := fun x => ⟨_, hx x⟩
  have hg : Continuous g := by
    rw [continuous_iff A]
    intro n
    exact ContinuousMap.continuous_of_continuous_uncurry _ (h n)
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨g, hg⟩

private theorem continuous_two_tuples (A : Based) (n m : Nat) :
    Continuous (fun x : (Fin n → A.carrier) × (Fin m → A.carrier) =>
      word A (List.ofFn x.1) * word A (List.ofFn x.2)) := by
  let l := List.ofFn (Sum.inl : Fin n → Fin n ⊕ Fin m)
  let r := List.ofFn (Sum.inr : Fin m → Fin n ⊕ Fin m)
  let read (i : Fin n ⊕ Fin m) (x : (Fin n → A.carrier) × (Fin m → A.carrier)) :=
    Sum.elim x.1 x.2 i
  have hc : ∀ i, Continuous (read i) := by
    intro i
    cases i with
    | inl a => exact (continuous_apply a).comp continuous_fst
    | inr b => exact (continuous_apply b).comp continuous_snd
  simpa only [l, r, List.map_append, List.map_ofFn, word_mul, read, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr] using
    continuous_family A (l ++ r) read hc

variable (A : Based) [LocallyCompactSpace A.carrier]

/-- Continuity with a locally compact parameter, without assuming joint
continuity on the full product of two final topologies. -/
theorem continuous_pointwise (f g : T → (J A).carrier) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t => f t * g t) := by
  have h : Continuous (fun x : (J A).carrier × T => f x.2 * x.1) := by
    apply continuous_product A
    intro n
    have hm : Continuous (fun x : (J A).carrier × (Fin n → A.carrier) =>
        x.1 * word A (List.ofFn x.2)) :=
      continuous_product A _ (fun m => continuous_two_tuples A m n)
    exact hm.comp (show Continuous (fun x : (Fin n → A.carrier) × T => (f x.2, x.1))
      from (hf.comp continuous_snd).prodMk continuous_fst)
  exact h.comp (show Continuous (fun t => (g t,t)) from hg.prodMk continuous_id)

def combine (p q : Rep I101 (J A)) : Rep I101 (J A) :=
  ⟨⟨fun t => p t * q t, continuous_pointwise A p q p.val.continuous q.val.continuous⟩, by
    intro t ht
    change p.val t * q.val t = (J A).pt
    rw [p.property _ ht, q.property _ ht]
    exact one_mul _⟩

theorem combine_apply (p q : Rep I101 (J A)) (t : I101 → I) :
    combine A p q t = p t * q t := rfl

theorem combine_congr {p q p' q' : Rep I101 (J A)} (hp : cl p = cl p') (hq : cl q = cl q') :
    cl (combine A p q) = cl (combine A p' q') := by
  obtain ⟨P⟩ : GenLoop.Homotopic p p' := Quotient.exact hp
  obtain ⟨Q⟩ : GenLoop.Homotopic q q' := Quotient.exact hq
  apply Quotient.sound
  change GenLoop.Homotopic _ _
  refine ⟨{ toFun := fun ty => P ty * Q ty
            continuous_toFun := continuous_pointwise A P Q P.continuous Q.continuous
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro y
    rw [P.apply_zero, Q.apply_zero]
    rfl
  · intro y
    rw [P.apply_one, Q.apply_one]
    rfl
  · intro t y hy
    exact congrArg₂ (· * ·) (P.eq_fst t hy) (Q.eq_fst t hy)

/-- Eckmann–Hilton with the order of factors used by HomotopyGroup.mul_spec. -/
theorem combine_class (p q : Rep I101 (J A)) : cl (combine A p q) = cl p * cl q := by
  have hp : cl p = cl (GenLoop.transAt dir GenLoop.const p) :=
    (mul_one (cl p)).symm.trans (HomotopyGroup.mul_spec (i := dir))
  have hq : cl q = cl (GenLoop.transAt dir q GenLoop.const) :=
    (one_mul (cl q)).symm.trans (HomotopyGroup.mul_spec (i := dir))
  refine (combine_congr A hp hq).trans (Eq.trans ?_ (HomotopyGroup.mul_spec (i := dir)).symm)
  apply congrArg cl
  apply GenLoop.ext
  intro t
  rw [combine_apply]
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split
  · exact one_mul _
  · exact mul_one _

theorem induced_power (k : Nat) (x : Group101 (J A)) :
    induced I101 (power A k) x = x ^ k := by
  refine Quotient.inductionOn x ?_
  intro p
  change cl (post (power A k) p) = cl p ^ k
  induction k with
  | zero =>
    have h : post (power A 0) p = GenLoop.const := GenLoop.ext _ _ fun _ => rfl
    rw [h, pow_zero]
    rfl
  | succ k ih =>
    have h : post (power A (k+1)) p = combine A (post (power A k) p) p :=
      GenLoop.ext _ _ fun y => pow_succ (p y) k
    rw [h, combine_class, ih, pow_succ]

/-- Geometric inputs for the upper bound. The first is a statement
of cellular approximation and the second is the relative nullhomotopy
provided by the power theorem on the fourth stage. -/
structure UpperData : Prop where
  onto : Function.Surjective (induced I101 (incl Y 4))
  null : ContinuousMap.HomotopicRel ((power Y 16).f.comp (incl Y 4).f)
    (ContinuousMap.const _ (J Y).pt) {(stage Y 4).pt}

theorem upper [LocallyCompactSpace Y.carrier] (h : UpperData) (x : Group101 (J Y)) :
    x ^ 16 = 1 := by
  rw [← induced_power]
  obtain ⟨z,rfl⟩ := h.onto x
  refine Quotient.inductionOn z ?_
  intro g
  obtain ⟨H⟩ := h.null
  apply Quotient.sound
  change GenLoop.Homotopic (post (power Y 16) (post (incl Y 4) g)) GenLoop.const
  refine ⟨{ toFun := fun ty => H (ty.1, g ty.2)
            continuous_toFun := by fun_prop
            map_zero_left := fun y => H.apply_zero (g y)
            map_one_left := fun y => H.apply_one (g y)
            prop' := fun t y hy => H.eq_fst t (show g y ∈ {(stage Y 4).pt} from
              g.property y hy) }⟩

end Barratt.Reduced

end
