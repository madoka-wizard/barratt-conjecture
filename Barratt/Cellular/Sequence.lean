import Barratt.Cellular.Remove
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma

/-! Disks on disjoint sums are products of disks. -/
noncomputable section
namespace Barratt.Cellular

namespace Disk
variable {L M : Type} [Fintype L] [Fintype M]

def restrict (e : L → M) : C(Disk M,Disk L) :=
  ⟨fun y => wrap (y.val ∘ e) ((pi_norm_le_iff_of_nonneg zero_le_one).mpr
    (fun i => coord y (e i))),by
    apply Continuous.subtype_mk
    change Continuous fun y : Disk M => fun i => y.val (e i)
    exact continuous_pi fun i => (continuous_apply _).comp continuous_subtype_val⟩

theorem narrow (e : L → M) (y : Disk M) (h : ‖y.val‖ < 1) :
    ‖(restrict e y).val‖ < 1 :=
  (pi_norm_lt_iff zero_lt_one).mpr fun i => (norm_le_pi_norm y.val (e i)).trans_lt h

def pair (x : Disk L) (y : Disk M) : Disk (L ⊕ M) :=
  wrap (Sum.elim x.val y.val) ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (by
    rintro (i|i)
    · exact coord x i
    · exact coord y i))

abbrev left : C(Disk (L ⊕ M),Disk L) := restrict Sum.inl
abbrev right : C(Disk (L ⊕ M),Disk M) := restrict Sum.inr

theorem pair_left (x : Disk L) (y : Disk M) : left (pair x y) = x := rfl
theorem pair_right (x : Disk L) (y : Disk M) : right (pair x y) = y := rfl

theorem pair_ext {x y : Disk (L ⊕ M)} (a : left x = left y) (b : right x = right y) :
    x = y := by
  apply Subtype.ext
  funext i
  cases i with
  | inl i => exact congrArg (fun z : Disk L => z.val i) a
  | inr i => exact congrArg (fun z : Disk M => z.val i) b

theorem pair_lt (z : Disk (L ⊕ M)) (a : ‖(left z).val‖ < 1) (b : ‖(right z).val‖ < 1) :
    ‖z.val‖ < 1 := by
  apply (pi_norm_lt_iff zero_lt_one).mpr
  rintro (i|i)
  · exact (norm_le_pi_norm (left z).val i).trans_lt a
  · exact (norm_le_pi_norm (right z).val i).trans_lt b

variable {ι : Type} [Fintype ι] {R : ι → Type} [∀ i, Fintype (R i)]

def sequence (x : ∀ i, Disk (R i)) : Disk (Σ i, R i) :=
  wrap (fun z => (x z.1).val z.2)
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun z => coord (x z.1) z.2))

abbrev pick (R : ι → Type) [∀ i, Fintype (R i)] (i : ι) :
    C(Disk (Σ j, R j),Disk (R i)) := restrict (Sigma.mk i)

theorem sequence_pick (x : ∀ i, Disk (R i)) (i : ι) : pick R i (sequence x) = x i := rfl

theorem sequence_ext {x y : Disk (Σ j, R j)}
    (h : ∀ i, pick R i x = pick R i y) : x = y := by
  apply Subtype.ext
  funext i
  exact congrArg (fun z : Disk (R i.1) => z.val i.2) (h i.1)

theorem sequence_lt (z : Disk (Σ j, R j)) (a : ∀ i, ‖(pick R i z).val‖ < 1) :
    ‖z.val‖ < 1 := by
  apply (pi_norm_lt_iff zero_lt_one).mpr
  intro i
  exact (norm_le_pi_norm (pick R i.1 z).val i.2).trans_lt (a i.1)

end Disk

end Barratt.Cellular

end

/-! Transport under maps that identify points of the distinguished
subspace, and the product formula for relative cell structures. -/
noncomputable section
namespace Barratt.Cellular

open Set Function

namespace Cells

variable {E F C B : Type} [TopologicalSpace E] [TopologicalSpace F]
    {S : Set E} {T : Set F} {L : C → Type} {M : B → Type}
    [∀ i, Fintype (L i)] [∀ j, Fintype (M j)]
    (d : Cells S L) (e : Cells T M)

def transport (q : C(E,F)) (hq : Surjective q)
    (base : ∀ x, q x ∈ T ↔ x ∈ S)
    (inj : ∀ x y, y ∉ S → q x = q y → x = y) : Cells T L where
  chart i := q.comp (d.chart i)
  cover y := by
    obtain ⟨x,rfl⟩ := hq y
    rcases d.cover x with h|⟨i,v,hv,rfl⟩
    · exact .inl ((base x).mpr h)
    · exact .inr ⟨i,v,hv,rfl⟩
  off i v h := fun g => d.off i v h ((base _).mp g)
  sep i j v w h g u := d.sep i j v w h g (inj _ _ (d.off _ _ g) u)
  inj i v w h g u := d.inj i v w h g (inj _ _ (d.off _ _ g) u)
  dim i j v w h u := d.dim i j v w h (inj _ _ (d.off _ _ h) u)
  drop i j v w h g u := d.drop i j v w h g (inj _ _ (d.off _ _ g) u)

abbrev sumShape (L : C → Type) (M : B → Type) (i : C × B) := L i.1 ⊕ M i.2

theorem sum_card (i : C × B) : Fintype.card (sumShape L M i) =
    Fintype.card (L i.1) + Fintype.card (M i.2) := Fintype.card_sum

def pair : Cells {z : E × F | z.1 ∈ S ∨ z.2 ∈ T} (sumShape L M) where
  chart i := ⟨fun z => (d.chart i.1 (Disk.left z),e.chart i.2 (Disk.right z)),
    ((d.chart i.1).continuous.comp Disk.left.continuous).prodMk
      ((e.chart i.2).continuous.comp Disk.right.continuous)⟩
  cover := by
    rintro ⟨x,y⟩
    rcases d.cover x with h|⟨i,v,hv,rfl⟩
    · exact .inl (.inl h)
    rcases e.cover y with h|⟨j,w,hw,rfl⟩
    · exact .inl (.inr h)
    exact .inr ⟨(i,j),Disk.pair v w,Disk.pair_lt _ hv hw,rfl⟩
  off i v h := by
    rintro (a|a)
    · exact d.off i.1 (Disk.left v) (Disk.narrow _ v h) a
    · exact e.off i.2 (Disk.right v) (Disk.narrow _ v h) a
  sep i j v w h g u := Prod.ext
    (d.sep _ _ (Disk.left v) (Disk.left w) (Disk.narrow _ v h) (Disk.narrow _ w g)
      (congrArg Prod.fst u))
    (e.sep _ _ (Disk.right v) (Disk.right w) (Disk.narrow _ v h) (Disk.narrow _ w g)
      (congrArg Prod.snd u))
  inj i v w h g u := Disk.pair_ext
    (d.inj _ _ _ (Disk.narrow _ v h) (Disk.narrow _ w g) (congrArg Prod.fst u))
    (e.inj _ _ _ (Disk.narrow _ v h) (Disk.narrow _ w g) (congrArg Prod.snd u))
  dim i j v w h u := by
    rw [sum_card,sum_card]
    exact Nat.add_le_add (d.dim _ _ _ _ (Disk.narrow _ w h) (congrArg Prod.fst u))
      (e.dim _ _ _ _ (Disk.narrow _ w h) (congrArg Prod.snd u))
  drop i j v w h g u := by
    rw [sum_card,sum_card]
    have a := congrArg Prod.fst u
    have b := congrArg Prod.snd u
    have p : ‖(Disk.left w).val‖ < 1 := Disk.narrow Sum.inl w g
    have q : ‖(Disk.right w).val‖ < 1 := Disk.narrow Sum.inr w g
    rcases (Disk.bound (Disk.left v)).eq_or_lt with hv|hv
    · exact Nat.add_lt_add_of_lt_of_le (d.drop _ _ _ _ hv p a) (e.dim _ _ _ _ q b)
    have ht : ‖(Disk.right v).val‖ = 1 :=
      le_antisymm (Disk.bound _) (le_of_not_gt fun u => h.not_lt (Disk.pair_lt v hv u))
    exact Nat.add_lt_add_of_le_of_lt (d.dim _ _ _ _ p a) (e.drop _ _ _ _ ht q b)

end Cells

end Barratt.Cellular

end

/-! Products of disks indexed by finite sequences. -/
noncomputable section
namespace Barratt.Cellular

open Set Function
namespace Cells
variable {E C : Type} [TopologicalSpace E] {S : Set E} {L : C → Type}
    [∀ i, Fintype (L i)] (d : Cells S L) (m : ℕ)

abbrev axes (L : C → Type) {m : ℕ} (a : Fin m → C) := Σ i, L (a i)

theorem axes_card (a : Fin m → C) :
    Fintype.card (axes L a) = ∑ i, Fintype.card (L (a i)) := Fintype.card_sigma

def powers : Cells {y : Fin m → E | ∃ i, y i ∈ S} (fun a : Fin m → C => axes L a) where
  chart a := ⟨fun z i => d.chart (a i) (Disk.pick (fun j => L (a j)) i z),
    continuous_pi fun i => (d.chart _).continuous.comp (Disk.pick _ i).continuous⟩
  cover y := by
    by_cases h : ∃ i, y i ∈ S
    · exact .inl h
    choose a v hv p using fun i => (d.cover (y i)).resolve_left (fun g => h ⟨i,g⟩)
    exact .inr ⟨a,Disk.sequence v,Disk.sequence_lt _ hv,funext p⟩
  off a v h := by
    rintro ⟨i,hi⟩
    exact d.off (a i) (Disk.pick (fun j => L (a j)) i v) (Disk.narrow _ v h) hi
  sep a b v w h g u := by
    funext i
    exact d.sep (a i) (b i) (Disk.pick (fun j => L (a j)) i v) (Disk.pick (fun j => L (b j)) i w)
      (Disk.narrow _ _ h) (Disk.narrow _ _ g) (congrFun u i)
  inj a v w h g u := by
    apply Disk.sequence_ext
    intro i
    exact d.inj (a i) (Disk.pick (fun j => L (a j)) i v) (Disk.pick (fun j => L (a j)) i w)
      (Disk.narrow _ _ h) (Disk.narrow _ _ g) (congrFun u i)
  dim a b v w g u := by
    rw [axes_card,axes_card]
    exact Finset.sum_le_sum fun i _ =>
      d.dim (a i) (b i) (Disk.pick (fun j => L (a j)) i v) (Disk.pick (fun j => L (b j)) i w)
        (Disk.narrow _ _ g) (congrFun u i)
  drop a b v w h g u := by
    rw [axes_card,axes_card]
    apply Finset.sum_lt_sum
    · exact fun i _ => d.dim (a i) (b i) (Disk.pick (fun j => L (a j)) i v) (Disk.pick (fun j => L (b j)) i w)
        (Disk.narrow _ _ g) (congrFun u i)
    · have ne : ¬ ∀ i, ‖(Disk.pick (fun j => L (a j)) i v).val‖ < 1 :=
        fun e => h.not_lt (Disk.sequence_lt v e)
      obtain ⟨i,hi⟩ := not_forall.mp ne
      exact ⟨i,Finset.mem_univ _,d.drop (a i) (b i) (Disk.pick (fun j => L (a j)) i v) (Disk.pick (fun j => L (b j)) i w)
        (le_antisymm (Disk.bound _) (le_of_not_gt hi)) (Disk.narrow _ _ g) (congrFun u i)⟩

theorem dimension {r : ℕ} (h : ∀ i, r ≤ Fintype.card (L i)) (a : Fin m → C) :
    m * r ≤ Fintype.card (axes L a) := by
  rw [axes_card]
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h (a i)))

end Cells

end Barratt.Cellular

end
