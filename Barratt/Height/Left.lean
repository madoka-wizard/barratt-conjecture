import Barratt.James.Power
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-! Left translation by an invertible-up-to-homotopy family of words
is a homotopy equivalence of mapping spaces. This gives the path
coherence needed to pass between the two suspension charts. -/
noncomputable section
namespace Barratt.Height

open Reduced Topology CategoryTheory
open scoped unitInterval

theorem path_onto {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    (e : ContinuousMap.HomotopyEquiv S T) {x y : S} (p : Path (e x) (e y)) :
    ∃ q : Path x y, (q.map e.continuous).Homotopic p := by
  let F := (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).functor
  let a := FundamentalGroupoid.mk x
  let b := FundamentalGroupoid.mk y
  let v : F.obj a ⟶ F.obj b := Path.Homotopic.Quotient.mk p
  have E : ∃ w : a ⟶ b, F.map w = v := ⟨F.preimage v,F.map_preimage v⟩
  obtain ⟨w,hw⟩ := E
  obtain ⟨q,hq⟩ := Quotient.exists_rep (show Path.Homotopic.Quotient x y from w)
  refine ⟨q,Path.Homotopic.Quotient.eq.mp ?_⟩
  exact (congrArg (fun r : a ⟶ b => F.map r) hq).trans hw

variable {A : Based} [LocallyCompactSpace A.carrier] {T : Type} [TopologicalSpace T]
    [LocallyCompactSpace T]

abbrev Func (T : Type) [TopologicalSpace T] (A : Based) := C(T,(J A).carrier)

def combine (p q : Func T A) : Func T A :=
  ⟨fun x => p x * q x,continuous_pointwise A _ _ p.continuous q.continuous⟩

theorem product_cont (p : Func T A) :
    Continuous (fun z : (J A).carrier × T => p z.2 * z.1) := by
  apply Reduced.continuous_product A
  intro n
  exact continuous_pointwise A _ _ (p.continuous.comp continuous_snd)
    ((continuous_tuple A n).comp continuous_fst)

def left (p : Func T A) : C(Func T A,Func T A) :=
  ⟨combine p,by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (product_cont p).comp (show Continuous (fun z : Func T A × T => (z.1 z.2,z.2))
      by fun_prop)⟩

def nil (T : Type) [TopologicalSpace T] (A : Based) : Func T A := ContinuousMap.const _ 1

theorem left_comp {p q : Func T A} (h : (combine p q).Homotopic (nil T A)) :
    ((left p).comp (left q)).Homotopic (ContinuousMap.id _) := by
  obtain ⟨H⟩ := h
  let r : C((I × Func T A) × T,(J A).carrier) :=
    ⟨fun z => H (z.1.1,z.2) * z.1.2 z.2,(product_cont H.toContinuousMap).comp
      (show Continuous (fun z : (I × Func T A) × T => (z.1.2 z.2,(z.1.1,z.2))) by fun_prop)⟩
  refine ⟨{ toContinuousMap := r.curry, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro f
    apply ContinuousMap.ext
    intro x
    change H (0,x) * f x = p x * (q x * f x)
    rw [H.apply_zero]
    exact mul_assoc _ _ _
  · intro f
    apply ContinuousMap.ext
    intro x
    change H (1,x) * f x = f x
    rw [H.apply_one]
    exact one_mul _

def translate {p q : Func T A} (a : (combine p q).Homotopic (nil T A))
    (b : (combine q p).Homotopic (nil T A)) :
    ContinuousMap.HomotopyEquiv (Func T A) (Func T A) where
  toFun := left p
  invFun := left q
  left_inv := left_comp b
  right_inv := left_comp a

end Barratt.Height
