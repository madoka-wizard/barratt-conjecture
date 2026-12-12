import Barratt.AS.Lucas

/-! Composition with the outer cup. In alternating rows its two
arguments have to be interchanged. -/
namespace Barratt.AS.Quad
variable {X : Type}

def outer (b : Bool) (r : ℕ) : Bin X :=
  if b then Bin.swap (higher r) else higher r

theorem outer_swap (b : Bool) (r : ℕ) :
    Bin.swap (outer (X := X) b r) = outer (!b) r := by cases b <;> rfl

theorem outer_good (b : Bool) (r : ℕ) : Bin.Good (outer (X := X) b r) := by
  cases b
  · exact Bin.good_higher _
  · exact (Bin.good_higher _).swap

theorem outer_local (b : Bool) (r : ℕ) : Bin.Local (outer (X := X) b r) := by
  cases b
  · exact Bin.local_higher _
  · exact fun h => Bin.local_higher _ h.symm

theorem band_outer_zero (b : Bool) (j p : ℕ) :
    band (Bin.delta (outer (X := X) b 0)) j p = 0 := by
  have he : band (Bin.delta (outer (X := X) b 0)) j p = band 0 j p := by
    apply band_eq
    intro a c ha hc
    have e (u v : Co X F₂) (hu : u [] = 0) (hv : v [] = 0) :
        Bin.delta (higher 0) u v = 0 := by
      change deltaCup 0 u v = 0
      rw [deltaCup_zero,hu,hv,scale_zero,scale_zero,zero_add]
    cases b
    · exact e a c ha hc
    · change d (higher 0 c a) + higher 0 c (d a) + higher 0 (d c) a = 0
      rw [add_right_comm]; exact e _ _ hc ha
  have hz (i k) : block (0 : Bin X) i k = 0 := rfl
  rw [he]; simp only [band,stripe,hz,weight_zero,Finset.sum_const_zero]

theorem outer_delta (b : Bool) (r : ℕ) :
    Bin.delta (outer (X := X) b (r+1)) = outer b r + outer (!b) r := by
  funext u v
  cases b
  · exact deltaCup_succ _ _ _
  · change d (higher (r+1) v u) + higher (r+1) v (d u) + higher (r+1) (d v) u =
      higher r v u + higher r u v
    rw [add_right_comm]; exact deltaCup_succ _ _ _

def mainTerm (b : Bool) (q p : ℕ) : Quad X :=
  ∑ j ∈ Finset.range (q+1), band (outer b (q-j)) j p

def above (b : Bool) (q p j : ℕ) : Quad X :=
  band (Bin.delta (outer b (q-j))) j p

def beside (b : Bool) (q p j : ℕ) : Quad X :=
  if p = 0 then 0 else C (band (outer b (q-j)) j (p-1))

def lower (b : Bool) (q p j : ℕ) : Quad X :=
  if j = 0 then 0 else
    band (outer b (q-j)) (j-1) p + row (band (outer (!b) (q-j)) (j-1) p)

theorem beside_sum (b : Bool) (q p : ℕ) :
    (∑ j ∈ Finset.range (q+1), beside (X := X) b q p j) =
      if p = 0 then 0 else C (mainTerm b q (p-1)) := by
  cases p <;> simp [beside,mainTerm,C_sum]

theorem outer_sum (b : Bool) (q p : ℕ) :
    (∑ j ∈ Finset.range (q+1), above (X := X) b q p j) +
    (∑ j ∈ Finset.range (q+1), lower b q p j) =
      if q = 0 then 0 else R (mainTerm (!b) (q-1) p) := by
  rw [Finset.sum_range_succ,show above (X := X) b q p q = 0 by
    rw [above,Nat.sub_self,band_outer_zero],add_zero]
  rw [Finset.sum_range_succ' (fun j => lower b q p j),
    show lower (X := X) b q p 0 = 0 from if_pos rfl,add_zero,← Finset.sum_add_distrib]
  cases q with
  | zero => rw [if_pos rfl,Finset.sum_range_zero]
  | succ q =>
    rw [if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one,mainTerm,R_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [above,show q+1-j = q-j+1 by omega,outer_delta,band_add,lower,if_neg (Nat.succ_ne_zero _),
      Nat.add_sub_add_right,Nat.add_sub_cancel]
    rw [add_comm (band (outer b _) _ _),add_assoc,← add_assoc
      (band (outer b _) _ _),twice,zero_add]; rfl

theorem main_delta (b : Bool) (q p : ℕ) :
    Same (delta (mainTerm (X := X) b q p)) (
      (if q = 0 then 0 else R (mainTerm (!b) (q-1) p)) +
      (if p = 0 then 0 else C (mainTerm b q (p-1)))) := by
  rw [← outer_sum,← beside_sum,mainTerm,delta_sum,add_assoc,
    add_comm (∑ j ∈ Finset.range (q+1), lower (X := X) b q p j),
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Same.sum
  intro j
  have h := band_delta (outer_good (X := X) b (q-j)) j p
  rw [outer_swap] at h
  exact h

def orient : ℕ → Bool
  | 0 => false
  | n+1 => !(orient n)

def ademGrid (q p : ℕ) : Quad X := mainTerm (orient q) q p

theorem ademSystem : System (ademGrid (X := X)) where
  good i j := by
    unfold ademGrid mainTerm
    apply Good.sum
    intro k
    exact band_good (outer_good _ _) (outer_local _ _) _ _
  chain i j := by
    have h := main_delta (X := X) (orient i) i j
    cases i with
    | zero => exact h
    | succ i =>
      simp only [bd,ademGrid,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,orient,Bool.not_not] at h ⊢
      exact h

end Barratt.AS.Quad
