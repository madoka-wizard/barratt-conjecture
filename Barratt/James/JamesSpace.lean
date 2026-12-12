import Barratt.Space

/-!
# The reduced James construction

Words with an occurrence of the base point are identified with the
shorter words obtained by deleting that occurrence. The topology is final
for all finite Cartesian powers, including the empty power. In particular
continuity out of J can be proved separately on each finite power.
-/

noncomputable section
namespace Barratt.Reduced

inductive Deletion (A : Based) : List A.carrier → List A.carrier → Prop
  | erase (xs ys) : Deletion A (xs ++ A.pt :: ys) (xs ++ ys)

def finiteWords (A : Based) : (Σ n : Nat, Fin n → A.carrier) → Quot (Deletion A) :=
  fun t => Quot.mk _ (List.ofFn t.2)

def J (A : Based) : Based where
  carrier := Quot (Deletion A)
  top := TopologicalSpace.coinduced (finiteWords A) inferInstance
  pt := Quot.mk _ []

def word (A : Based) (xs : List A.carrier) : (J A).carrier := Quot.mk _ xs

theorem empty (A : Based) : word A [] = (J A).pt := rfl

theorem delete (A : Based) (xs ys : List A.carrier) :
    word A (xs ++ A.pt :: ys) = word A (xs ++ ys) :=
  Quot.sound (.erase xs ys)

@[elab_as_elim]
theorem induction_word (A : Based) {P : (J A).carrier → Prop} (x : (J A).carrier)
    (h : ∀ xs, P (word A xs)) : P x := Quot.inductionOn x h

theorem finiteWords_surjective (A : Based) : Function.Surjective (finiteWords A) := by
  intro y
  refine Quot.inductionOn y ?_
  intro xs
  exact ⟨⟨xs.length, xs.get⟩, congrArg (Quot.mk _) (List.ofFn_get xs)⟩

theorem continuous_iff (A : Based) {T : Type} [TopologicalSpace T]
    (f : (J A).carrier → T) :
    Continuous f ↔ ∀ n : Nat, Continuous (fun x : Fin n → A.carrier => f (word A (List.ofFn x))) :=
  (continuous_coinduced_dom (f := finiteWords A) (g := f)).trans continuous_sigma_iff

theorem continuous_tuple (A : Based) (n : Nat) :
    Continuous (fun x : Fin n → A.carrier => word A (List.ofFn x)) :=
  (continuous_iff A id).mp continuous_id n

/-- Continuously varying letters indexed by a fixed list produce a
continuous map into J. The indices may occur with multiplicity. -/
theorem continuous_family (A : Based) {T ι : Type} [TopologicalSpace T]
    (indices : List ι) (f : ι → T → A.carrier) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun t => word A (indices.map (fun i => f i t))) := by
  have he (t : T) : indices.map (fun i => f i t) =
      List.ofFn (fun j => f (indices.get j) t) := by
    change _ = List.ofFn ((fun i => f i t) ∘ indices.get)
    rw [← List.map_ofFn, List.ofFn_get]
  simp_rw [he]
  exact (continuous_tuple A indices.length).comp
    (continuous_pi (f := fun t j => f (indices.get j) t) (fun j => hf (indices.get j)))

/-- Descent of a based word formula from the finite Cartesian powers. -/
def lift (A B : Based) (f : List A.carrier → B.carrier) (h₀ : f [] = B.pt)
    (hd : ∀ xs ys, f (xs ++ A.pt :: ys) = f (xs ++ ys))
    (hc : ∀ n : Nat, Continuous (fun x : Fin n → A.carrier => f (List.ofFn x))) :
    (J A).Map B where
  f := ⟨Quot.lift f (by intro x y h; cases h with | erase xs ys => exact hd xs ys),
        (continuous_iff A _).mpr hc⟩
  base := h₀

variable {A B : Based}

def map (u : A.Map B) : (J A).Map (J B) :=
  lift A (J B) (fun xs => word B (xs.map u.f)) rfl
    (by
      intro xs ys
      simp only [List.map_append, List.map_cons, u.base]
      exact delete B _ _)
    (by
      intro n
      simp only [List.map_ofFn]
      exact (continuous_tuple B n).comp
        (continuous_pi (f := fun x => u.f ∘ x) (fun i => u.f.continuous.comp (continuous_apply i))))

theorem map_word (u : A.Map B) (xs : List A.carrier) :
    (map u).f (word A xs) = word B (xs.map u.f) := rfl

/-- A pair of letters determines a single letter of the smash square. -/
def pair (A : Based) (x y : A.carrier) : (A.smash A).carrier := Quot.mk _ (x,y)

theorem pair_left (A : Based) (a : A.carrier) : pair A A.pt a = (A.smash A).pt :=
  Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩

theorem pair_right (A : Based) (a : A.carrier) : pair A a A.pt = (A.smash A).pt :=
  Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩

theorem continuous_pair (A : Based) :
    Continuous (fun p : A.carrier × A.carrier => pair A p.1 p.2) :=
  continuous_quot_mk

end Barratt.Reduced
