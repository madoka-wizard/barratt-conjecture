import Barratt.Sym.Q.Tensor

/-! The upper projection of a square of an excess class is computed by
the ordinary Adem relation. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Q
open Steen.Space
variable {u v w : Op S} {x y : Op (loops S k)}

open Steen

def expansion (k p j i : ℕ) (u : Op S) : Classes (space S k) :=
  ∑ t ∈ Finset.range (i/2+1), if oddBin (p+j-1-t) (i-2*t)
    then beta k (p+t) (j+i-2*t) (square (p+k) t u) else 0

theorem act_expansion (f : Map T S) (hp : 0 < p) (hj : 0 < j) (h : Cycle (p+k) u) (i : ℕ) :
    act k f (expansion k p j i u) = expansion k p j i (rest f u) := by
  rw [expansion,map_sum,expansion]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_range] at ht
  split
  · have H : Cycle (p+t+k) (square (p+k) t u) := by rw [add_right_comm]; exact h.square t
    rw [act_beta f (by omega : 0 < p+t) (by omega : 0 < j+i-2*t) H,rest_square]
  · exact map_zero _

theorem proj_expansion (hp : 0 < p) (hj : 0 < j) (l : i < 2*(p+j))
    (h : Cycle (p+k) u) :
    proj S k (expansion k p j i u) =
      op S (p+k+(p+j)) i (cls (square (p+k) (p+j) u)) := by
  rw [op_cycle (h.square _),Adem.ordinary h l,short_sum,expansion,map_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_range] at ht
  split
  · have H : Cycle (p+t+k) (square (p+k) t u) := by rw [add_right_comm]; exact h.square t
    rw [proj_beta (by omega : 0 < p+t) (by omega : 0 < j+i-2*t) H,Adem.composed,
      show p+t+k=p+k+t by omega,show p+t+(j+i-2*t)=i+(p+j)-t by omega]
  · exact map_zero _

theorem expansion_mem (hp : 0 < p) (hj : 0 < j) (e : 2*p+j+i=r+1) (h : Cycle (p+k) u) :
    expansion k p j i u ∈ group (space S k) (r+k+1) := by
  apply Submodule.sum_mem
  intro t ht
  rw [Finset.mem_range] at ht
  split
  · have H : Cycle (p+t+k) (square (p+k) t u) := by rw [add_right_comm]; exact h.square t
    exact beta_mem (by omega : 0 < p+t) (by omega : 0 < j+i-2*t) (by omega) H
  · exact Submodule.zero_mem _

theorem polar_expansion (a : Law S) (hp : 0 < p) (hj : 1 < j) (e : j+i ≤ k)
    (h : Cycle (p+k) u) (z : cls (a.cop u) = 0) : polar k a (expansion k p j i u) = 0 := by
  rw [expansion,map_sum]
  apply Finset.sum_eq_zero
  intro t ht
  rw [Finset.mem_range] at ht
  split
  · have H : Cycle (p+t+k) (square (p+k) t u) := by rw [add_right_comm]; exact h.square t
    exact polar_beta (by omega : 0 < p+t) (by omega : 1 < j+i-2*t) (by omega) H
      (a.cop_square h z _)
  · exact map_zero _

theorem square_beta_high (hp : 0 < p) (hj : 1 < j) (e : j+i < k) (l : j+i ≤ p)
    (h : Cycle (p+k) u) : op (space S k) (p+k+(p+j)) i (beta k p j u) =
    expansion k p j i u := by
  have H := fund_cycle (p+k)
  have hj' : 0 < j := by omega
  have E : cls ((kLaw (p+k)).cop (fund (p+k))) = 0 := by
    rw [Law.cop,kLaw_sum,cancel,map_zero]
  have B : beta k p j (fund (p+k)) ∈ group (space (K (p+k)) k) (p+k+(p+j)) := by
    have q := beta_mem hp hj' (r := 2*p+j-1) (by omega) H
    rwa [show 2*p+j-1+k+1=p+k+(p+j) by omega] at q
  have Z : op (space (K (p+k)) k) (p+k+(p+j)) i (beta k p j (fund (p+k))) =
      expansion k p j i (fund (p+k)) := by
    refine compare hp (by omega : 0 < k) (r := 2*p+j+i-1) (by omega) (by omega) (by omega)
      ?_ (expansion_mem hp hj' (by omega) H) ?_ ?_
    · have q := op_mem B i
      rw [show 2*p+j+i-1+k+1=p+k+(p+j)+i by omega]; exact q
    · rw [proj_sq B,proj_beta hp hj' H,proj_expansion hp hj' (by omega) H]
    · rw [polar_sq _ B,polar_beta hp hj (by omega) H E,map_zero,polar_expansion _ hp hj e.le H E]
  have t := congrArg (act k (classify h)) Z
  rwa [act_sq _ B,act_beta _ hp hj' H,act_expansion _ hp hj' H,classify_fund] at t

end Q

end Barratt.Sym

end

/-! The primary operations on excess classes needed in degrees 97 through 104. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Q
open Steen.Space
variable {u v w : Op S} {x y : Op (loops S k)}

theorem sq1_beta2 (h : Cycle (48+32) u) :
    op (space S 32) 130 1 (beta 32 48 2 u) =
      beta 32 48 3 u := by
  have E := square_beta_high (p := 48) (k := 32) (j := 2) (i := 1)
    (by decide) (by decide) (by decide) (by decide) h
  refine E.trans ?_
  rw [expansion,show 1/2+1 = 1 by decide]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty]
  change 0 + beta 32 48 3 (square 80 0 u) = _
  simp only [zero_add,show square 80 0 u = u from h.identity_sq]

theorem sq2_beta2 (h : Cycle (48+32) u) :
    op (space S 32) 130 2 (beta 32 48 2 u) =
      beta 32 49 2 (square 80 1 u) := by
  have E := square_beta_high (p := 48) (k := 32) (j := 2) (i := 2)
    (by decide) (by decide) (by decide) (by decide) h
  refine E.trans ?_
  rw [expansion,show 2/2+1 = 2 by decide]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty]
  change 0 + 0 + beta 32 49 2 (square 80 1 u) = _
  simp only [zero_add]

theorem sq4_beta2 (h : Cycle (48+32) u) :
    op (space S 32) 130 4 (beta 32 48 2 u) =
      beta 32 50 2 (square 80 2 u) := by
  have E := square_beta_high (p := 48) (k := 32) (j := 2) (i := 4)
    (by decide) (by decide) (by decide) (by decide) h
  refine E.trans ?_
  rw [expansion,show 4/2+1 = 3 by decide]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty]
  change 0 + 0 + 0 + beta 32 50 2 (square 80 2 u) = _
  simp only [zero_add]

theorem sq4_beta3 (h : Cycle (48+32) u) :
    op (space S 32) 131 4 (beta 32 48 3 u) =
      beta 32 50 3 (square 80 2 u) := by
  have E := square_beta_high (p := 48) (k := 32) (j := 3) (i := 4)
    (by decide) (by decide) (by decide) (by decide) h
  refine E.trans ?_
  rw [expansion,show 4/2+1 = 3 by decide]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty]
  change 0 + 0 + 0 + beta 32 50 3 (square 80 2 u) = _
  simp only [zero_add]

theorem sq4_beta2_49 (h : Cycle (49+32) u) :
    op (space S 32) 132 4 (beta 32 49 2 u) =
      beta 32 51 2 (square 81 2 u) := by
  have E := square_beta_high (p := 49) (k := 32) (j := 2) (i := 4)
    (by decide) (by decide) (by decide) (by decide) h
  refine E.trans ?_
  rw [expansion,show 4/2+1 = 3 by decide]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty]
  change 0 + 0 + 0 + beta 32 51 2 (square 81 2 u) = _
  simp only [zero_add]

theorem sq1_beta8 (h : Cycle (48+32) u) :
    op (space S 32) 136 1 (beta 32 48 8 u) =
      beta 32 48 9 u := by
  have E := square_beta_high (p := 48) (k := 32) (j := 8) (i := 1)
    (by decide) (by decide) (by decide) (by decide) h
  refine E.trans ?_
  rw [expansion,show 1/2+1 = 1 by decide]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty]
  change 0 + beta 32 48 9 (square 80 0 u) = _
  simp only [zero_add,show square 80 0 u = u from h.identity_sq]

theorem expand8 (_h : Cycle (48+32) u) :
    expansion 32 48 1 8 u =
      beta 32 49 7 (square 80 1 u) +
      beta 32 50 5 (square 80 2 u) +
      beta 32 52 1 (square 80 4 u) := by
  rw [expansion,show 8/2+1 = 5 by decide]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty]
  change 0 + 0 + beta 32 49 7 (square 80 1 u) + beta 32 50 5 (square 80 2 u) + 0 + beta 32 52 1 (square 80 4 u) = _
  simp only [zero_add,add_zero]

end Q

end Barratt.Sym

end

/-! The four off-diagonal terms in the square of the first excess class. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Q
open Steen.Space
variable {u v w : Op S} {x y : Op (loops S k)}

def correction (u : Op S) := ∑ i ∈ Finset.range 4, mult 0 (square 48 i u) (square 48 (8-i) u)

theorem correction_cycle (h : Cycle 48 u) : Cycle 104 (correction u) := by
  apply Finset.sum_induction _ (Cycle 104) (fun _ _ h g => h.add g) (Cycle.zero _ _)
  intro i hi
  rw [Finset.mem_range] at hi
  have E := (h.square i).prod (h.square (8-i))
  rw [show 48+i+(48+(8-i)) = 104 by omega] at E
  exact E

theorem rest_correction (f : Map T S) (u : Op S) :
    rest f (correction u) = correction (rest f u) := by
  simp only [correction,rest_sum,rest_mult,rest_square]

theorem polar_correction (a : Stages S 32 48) {x : Op (loops S 32)} (h : Cycle 48 x) :
    polar 32 a.law (down S 32 104 (cls (correction x))) =
      ∑ i ∈ Finset.range 4,
        (tensor S 32 104 (square 48 i x) (square 48 (8-i) x) +
         tensor S 32 104 (square 48 (8-i) x) (square 48 i x)) := by
  rw [correction,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  exact polar_product a (by decide : 0 < 104) (h.square i) (h.square (8-i))
    (by omega) (by omega) (by omega)

theorem pair_nine {W : Type} [AddCommGroup W] (t : ℕ → ℕ → W) :
    ∑ i ∈ Finset.range (8+1), t i (8-i) =
      t 4 4 + ∑ i ∈ Finset.range 4, (t i (8-i) + t (8-i) i) := by
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,Nat.reduceSub,
    Nat.reduceAdd]
  abel

theorem polar_eight (a : Stages S 32 48) (h : Cycle 80 u) :
    polar 32 a.law (op (space S 32) 129 8 (beta 32 48 1 u)) =
    polar 32 a.law (expansion 32 48 1 8 u + down S 32 104 (cls (correction (slope 32 u)))) := by
  have E := a.law.cop_low a.clean a.finite a.starts h (by decide)
  have H := h.slope (n := 48) (k := 32)
  have B : beta 32 48 1 u ∈ group (space S 32) 129 :=
    beta_mem (p := 48) (k := 32) (r := 96) (by decide) (by decide) (by decide) h
  have D (i : ℕ) := a.law.cop_square h E i
  have P1 := polar_beta (p := 49) (k := 32) (j := 7) (by decide) (by decide) (by decide)
    (h.square 1) (D 1)
  have P2 := polar_beta (p := 50) (k := 32) (j := 5) (by decide) (by decide) (by decide)
    (h.square 2) (D 2)
  have P4 := polar_one (p := 52) (k := 32) (by decide) (by decide) (h.square 4) (D 4)
  have P0 := polar_one (p := 48) (k := 32) (by decide) (by decide) h E
  have Q0 := sq_tensor (S := S) (k := 32) (by decide : 0 < 96) H H (by decide) 8
  change polar 32 a.law (beta 32 48 1 u) = tensor S 32 96 (slope 32 u) (slope 32 u) at P0
  change polar 32 a.law (beta 32 52 1 (square 80 4 u)) =
    tensor S 32 104 (slope 32 (square 80 4 u)) (slope 32 (square 80 4 u)) at P4
  have s4 : slope 32 (square 80 4 u) = square 48 4 (slope 32 u) :=
    slope_square (n := 48) (k := 32) h.dim h.red 4
  rw [s4] at P4
  rw [polar_sq _ B,P0]
  refine Q0.trans ?_
  rw [map_add,polar_correction a H,expand8 h,map_add,map_add,P1,P2,P4,zero_add,zero_add]
  exact pair_nine (fun i j => tensor S 32 104 (square 48 i (slope 32 u)) (square 48 j (slope 32 u)))

end Q

end Barratt.Sym

end

/-! The excess-one relation at degree 104 and the three primary vanishings
needed to define the secondary operation. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Q
open Steen.Space
variable {u v w : Op S} {x y : Op (loops S k)}

theorem compare_at {n d k r : ℕ} (e : n = d+k)
    (pd : 0 < d) (pk : 0 < k) (pr : 0 < r)
    (l : r < 3*d) (b : r+1 < 2*d+k) :
    ∃ a : Stages (K n) k d, ∀ {z z' : Classes (space (K n) k)},
      z ∈ group (space (K n) k) (r+k+1) → z' ∈ group (space (K n) k) (r+k+1) →
      proj _ _ z = proj _ _ z' → polar k a.law z = polar k a.law z' → z = z' := by
  subst n
  exact ⟨kStages d k pd,fun {_ _} => Q.compare pd pk pr l b⟩

theorem eight_universal (h : Cycle 80 (fund 80)) :
    op (space (K 80) 32) 129 8 (beta 32 48 1 (fund 80)) =
      expansion 32 48 1 8 (fund 80) +
      down (K 80) 32 104 (cls (correction (slope 32 (fund 80)))) := by
  obtain ⟨a,t⟩ := compare_at (d := 48) (k := 32) (r := 104) (n := 80) rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have B : beta 32 48 1 (fund 80) ∈ group (space (K 80) 32) 129 :=
    beta_mem (p := 48) (k := 32) (r := 96) (by decide) (by decide) (by decide) h
  have C := correction_cycle (h.slope (n := 48) (k := 32))
  have D := down_mem (by decide : 0 < 104) C
  have M := expansion_mem (p := 48) (k := 32) (j := 1) (i := 8) (r := 104)
    (by decide) (by decide) (by decide) h
  refine t (op_mem B 8) ((group (space (K 80) 32) 137).add_mem M D) ?_ (polar_eight a h)
  have E := proj_expansion (p := 48) (k := 32) (j := 1) (i := 8)
    (by decide) (by decide) (by decide) h
  rw [proj_sq B,map_add,proj_down (by decide : 0 < 104) C,add_zero,E,
    proj_beta (p := 48) (k := 32) (by decide) (by decide : 0 < 1) h]

theorem sq8_beta1 (h : Cycle 80 u) :
    op (space S 32) 129 8 (beta 32 48 1 u) =
      beta 32 49 7 (square 80 1 u) + beta 32 50 5 (square 80 2 u) +
      beta 32 52 1 (square 80 4 u) + down S 32 104 (cls (correction (slope 32 u))) := by
  have f := fund_cycle 80
  have B : beta 32 48 1 (fund 80) ∈ group (space (K 80) 32) 129 :=
    beta_mem (p := 48) (k := 32) (r := 96) (by decide) (by decide) (by decide) f
  have C := correction_cycle (f.slope (n := 48) (k := 32))
  have e := congrArg (act 32 (classify h)) (eight_universal f)
  rw [act_sq _ B,act_beta _ (p := 48) (k := 32) (by decide) (by decide : 0 < 1) f,
    map_add,act_expansion _ (p := 48) (k := 32) (by decide) (by decide : 0 < 1) f,
    act_down _ (by decide : 0 < 104) C.mem,res_cls,rest_correction,← slope_rest,classify_fund,
    expand8 h] at e
  exact e

theorem primary (h : Cycle 80 u) (e : cls (square 80 2 u) = 0)
    (g : cls (square 81 2 (square 80 1 u)) = 0) :
    let y := beta 32 48 2 u
    let B := space S 32
    op B 130 4 y = 0 ∧ op B 131 4 (op B 130 1 y) = 0 ∧
      op B 132 4 (op B 130 2 y) = 0 := by
  dsimp only
  rw [sq4_beta2 h,sq1_beta2 h,sq4_beta3 h,sq2_beta2 h,sq4_beta2_49 (h.square 1)]
  exact ⟨beta_vanish (p := 50) (k := 32) (j := 2) (by decide) (by decide) (by decide)
    (h.square 2) e,beta_vanish (p := 50) (k := 32) (j := 3) (by decide) (by decide)
      (by decide) (h.square 2) e,beta_vanish (p := 51) (k := 32) (j := 2)
        (by decide) (by decide) (by decide) ((h.square 1).square 2) g⟩

end Q

end Barratt.Sym

end
