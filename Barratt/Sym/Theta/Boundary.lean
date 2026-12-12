import Barratt.Sym.Corr

/-! The three-term relation defining the secondary operation.
The indices count the increase in degree. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Theta
open Steen.Space
variable {u v w : Op S}

open Steen

theorem adem44 (h : Cycle n u) :
    cls (square (n+4) 4 (square n 4 u)) =
    cls (square (n+1) 7 (square n 1 u)) + cls (square (n+2) 6 (square n 2 u)) := by
  rw [Adem.ordinary h (by decide : 4 < 2*4),short_sum,show 4/2+1=3 by decide]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty]
  change 0 + 0 + cls (square (n+1) 7 (square n 1 u)) +
    cls (square (n+2) 6 (square n 2 u)) = _
  rw [zero_add,zero_add]

theorem adem34 (h : Cycle n u) :
    cls (square (n+4) 3 (square n 4 u)) = cls (square n 7 u) := by
  rw [Adem.ordinary h (by decide : 3 < 2*4),short_sum,show 3/2+1=2 by decide]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty]
  change 0 + cls (square n 7 (square n 0 u)) + 0 = _
  rw [zero_add,add_zero,h.identity_sq]

theorem adem24 (h : Cycle n u) :
    cls (square (n+4) 2 (square n 4 u)) =
    cls (square n 6 u) + cls (square (n+1) 5 (square n 1 u)) := by
  rw [Adem.ordinary h (by decide : 2 < 2*4),short_sum,show 2/2+1=2 by decide]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty]
  change 0 + cls (square n 6 (square n 0 u)) + cls (square (n+1) 5 (square n 1 u)) = _
  rw [zero_add,h.identity_sq]

theorem adem12 (h : Cycle n u) :
    cls (square (n+2) 1 (square n 2 u)) = cls (square n 3 u) := by
  rw [Adem.ordinary h (by decide : 1 < 2*2),short_sum,show 1/2+1=1 by decide]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty]
  change 0 + cls (square n 3 (square n 0 u)) = _
  rw [zero_add,h.identity_sq]

theorem adem53 (h : Cycle n u) :
    cls (square (n+3) 5 (square n 3 u)) = 0 := by
  rw [Adem.ordinary h (by decide : 5 < 2*3),short_sum,show 5/2+1=3 by decide]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty]
  change (0 : Classes S)+0+0+0 = _
  simp

def first (i : ℕ) (u : Op S) := square (130+i) 4 (square 130 i u)
def relation (u : Op S) :=
  square 134 4 (first 0 u) + square 135 3 (first 1 u) + square 136 2 (first 2 u)

theorem first_cycle (h : Cycle 130 u) (i : ℕ) : Cycle (130+i+4) (first i u) :=
  (h.square i).square 4

theorem relation_cycle (h : Cycle 130 u) : Cycle 138 (relation u) :=
  (((first_cycle h 0).square 4).add ((first_cycle h 1).square 3)).add
    ((first_cycle h 2).square 2)

theorem relation_cls (h : Cycle 130 u) : cls (relation u) = 0 := by
  have E := (h.square 2).square 1
  have t := E.congr_sq (h.square 3) (adem12 h) 5
  rw [adem53 h] at t
  rw [relation,first,first,first,h.identity_sq,map_add,map_add,adem44 h,adem34 (h.square 1),
    adem24 (h.square 2),t,add_zero]
  exact (show ∀ x y : Classes S, x+y+x+y=0 by
    intro x y; rw [add_right_comm x y x,add_self,zero_add,add_self]) _ _

end Theta

end Barratt.Sym

end

/-! A choice of the universal Adem primitive and the resulting
secondary cocycle, including functoriality for all three choices. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y : Type} {n m i j k d r p q : ℕ}

namespace Theta
open Steen.Space
variable {u v w : Op S}

theorem first_nat (f : Map T S) (i : ℕ) (u : Op S) :
    rest f (first i u) = first i (rest f u) := by
  simp only [first,rest_square]

@[simp] theorem first_zero (S : Obj) (i : ℕ) : first i (0 : Op S) = 0 := by
  simp only [first,Adem.square_zero]

theorem relation_nat (f : Map T S) (u : Op S) :
    rest f (relation u) = relation (rest f u) := by
  simp only [relation,first_nat,rest_add,rest_square]

theorem exists_Z : ∃ t : Op (K 130), Degree 137 t ∧ Reduced t ∧ diff t = relation (fund 130) :=
  primitive (relation_cycle (fund_cycle _)).dim (relation_cycle (fund_cycle _)).red
    (relation_cls (fund_cycle _))

def Z (h : Cycle 130 u) := rest (classify h) exists_Z.choose

theorem Z_dim (h : Cycle 130 u) : Degree 137 (Z h) :=
  exists_Z.choose_spec.1.rest _
theorem Z_red (h : Cycle 130 u) : Reduced (Z h) :=
  exists_Z.choose_spec.2.1.rest _
theorem Z_diff (h : Cycle 130 u) : diff (Z h) = relation u := by
  rw [Z,← rest_diff,exists_Z.choose_spec.2.2,relation_nat,classify_fund]

theorem classify_rest {n : ℕ} (f : Map T S) (h : Cycle n u) :
    f.then (classify h) = classify (h.rest f) := by
  apply classify_eq
  rw [← rest_rest,classify_fund,classify_fund]

theorem Z_nat (f : Map T S) (h : Cycle 130 u) :
    rest f (Z h) = Z (h.rest f) := by rw [Z,rest_rest,classify_rest]; rfl

theorem Z_zero (S : Obj) : Z (Cycle.zero S 130) = 0 := by
  have E : classify (Cycle.zero S 130) = Map.zero S _ := by
    apply classify_eq
    rw [classify_fund,(fund_cycle _).red.zero_map]
  rw [Z,E,exists_Z.choose_spec.2.1.zero_map]

structure Witness (i : ℕ) (u : Op S) where
  co : Op S
  dim : Degree (133+i) co
  red : Reduced co
  eq : diff co = first i u

def Witness.pre (a : Witness i u) (f : Map T S) : Witness i (rest f u) :=
  ⟨rest f a.co,a.dim.rest _,a.red.rest _,by rw [← rest_diff,a.eq,first_nat]⟩

theorem witness_exists (i : ℕ) (h : Cycle 130 u) (e : cls (first i u) = 0) :
    Nonempty (Witness i u) := by
  have g : Cycle (133+i+1) (first i u) := by
    rw [show 133+i+1=130+i+4 by omega]; exact first_cycle h i
  obtain ⟨w,d,b,e⟩ := primitive g.dim g.red e
  exact ⟨w,d,b,e⟩

structure Data (S : Obj) where
  val : Op S
  cycle : Cycle 130 val
  a : Witness 0 val
  b : Witness 1 val
  c : Witness 2 val

namespace Data
variable (t : Data S)

def pre (t : Data S) (f : Map T S) : Data T :=
  ⟨rest f t.val,t.cycle.rest _,t.a.pre f,t.b.pre f,t.c.pre f⟩

def theta (t : Data S) := Z t.cycle + (corr 133 4 t.a.co + corr 134 3 t.b.co + corr 135 2 t.c.co)

theorem theta_cycle : Cycle 137 t.theta := by
  refine ⟨(Z_dim t.cycle).add (((corr_dim (n := 133) (k := 4) t.a.dim (by decide : 4 ≤ 133)).add
    (corr_dim (n := 134) (k := 3) t.b.dim (by decide : 3 ≤ 134))).add (corr_dim (n := 135) (k := 2) t.c.dim (by decide : 2 ≤ 135))),
    (Z_red t.cycle).add (((corr_red t.a.red 133 4).add (corr_red t.b.red 134 3)).add
      (corr_red t.c.red 135 2)),?_⟩
  rw [theta,diff_add,diff_add,diff_add,Z_diff,corr_diff (n := 133) (k := 4) t.a.dim (by decide : 4 ≤ 133),
    corr_diff (n := 134) (k := 3) t.b.dim (by decide : 3 ≤ 134),corr_diff (n := 135) (k := 2) t.c.dim (by decide : 2 ≤ 135),
    t.a.eq,t.b.eq,t.c.eq,relation,cancel]

theorem theta_nat (f : Map T S) : rest f t.theta = (t.pre f).theta := by
  simp only [theta,pre,Witness.pre,rest_add,corr_rest,Z_nat]

end Data

end Theta

end Barratt.Sym

end

/-! Exact change-of-choice formula for the secondary value. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y : Type} {n m i j k d r p q : ℕ}
namespace Theta
open Steen.Space
variable {u v w : Op S}

namespace Witness

theorem together (a : Witness i u) (b : Witness i v) (e : u=v) :
    Cycle (133+i) (a.co+b.co) :=
  ⟨a.dim.add b.dim,a.red.add b.red,by rw [diff_add,a.eq,b.eq,e,cancel]⟩

theorem change (a : Witness i u) (b : Witness i v) (e : u=v) (p : 0 < k) (l : k ≤ 133+i) :
    cls (corr (133+i) k a.co) + cls (corr (133+i) k b.co) =
      op S (133+i) k (cls (a.co+b.co)) :=
  corr_change a.dim a.red b.dim b.red (by rw [a.eq,b.eq,e]) p l

end Witness

namespace Data

theorem change (a b : Data S) (e : a.val = b.val) :
    cls a.theta + cls b.theta =
      op S 133 4 (cls (a.a.co+b.a.co)) + op S 134 3 (cls (a.b.co+b.b.co)) +
      op S 135 2 (cls (a.c.co+b.c.co)) := by
  have E : Z a.cycle = Z b.cycle := by
    have H (u v : Op S) (h : Cycle 130 u) (g : Cycle 130 v) (q : u=v) : Z h = Z g := by
      subst v; rfl
    exact H _ _ _ _ e
  have A := a.a.change b.a e (by decide : 0 < 4) (by decide)
  have B := a.b.change b.b e (by decide : 0 < 3) (by decide)
  have C := a.c.change b.c e (by decide : 0 < 2) (by decide)
  change cls (corr 133 4 a.a.co) + cls (corr 133 4 b.a.co) = op S 133 4 _ at A
  change cls (corr 134 3 a.b.co) + cls (corr 134 3 b.b.co) = op S 134 3 _ at B
  change cls (corr 135 2 a.c.co) + cls (corr 135 2 b.c.co) = op S 135 2 _ at C
  rw [← A,← B,← C,theta,theta,E]
  simp only [map_add]
  rw [add_add_add_comm (cls (Z b.cycle)),add_self,zero_add]
  abel

theorem zero_value (a : Data S) (e : a.val = 0) :
    cls a.theta = op S 133 4 (cls a.a.co) + op S 134 3 (cls a.b.co) +
      op S 135 2 (cls a.c.co) := by
  have E : Z a.cycle = 0 := by
    have H (u : Op S) (h : Cycle 130 u) (q : u=0) : Z h = 0 := by subst u; exact Z_zero _
    exact H _ _ e
  have ha : diff a.a.co = 0 := a.a.eq.trans (by rw [e,first_zero])
  have hb : diff a.b.co = 0 := a.b.eq.trans (by rw [e,first_zero])
  have hc : diff a.c.co = 0 := a.c.eq.trans (by rw [e,first_zero])
  rw [theta,E,zero_add,corr,corr,corr,ha,hb,hc,mult_zero,mult_zero,mult_zero,add_zero,
    add_zero,add_zero,map_add,map_add,
    op_cycle (show Cycle 133 a.a.co from ⟨a.a.dim,a.a.red,ha⟩),
    op_cycle (show Cycle 134 a.b.co from ⟨a.b.dim,a.b.red,hb⟩),
    op_cycle (show Cycle 135 a.c.co from ⟨a.c.dim,a.c.red,hc⟩)]

end Data

end Theta

end Barratt.Sym

end

/-! A preferred set of witnesses on a coboundary and the indeterminacy
of the value when its input is exact. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y : Type} {n m i j k d r p q : ℕ}
namespace Theta
open Steen.Space
variable {u v w : Op S}

theorem forms_starts (n k : ℕ) : Starts (forms n) k := by
  intro i x _ h
  have E := (forms_connect n).cls h
  change cls x = cls (rest (Map.zero (forms n) _) x) at E
  rwa [h.red.zero_map,map_zero] at E

def standard (i : ℕ) (u : Op S) :=
  if i = 0 then corr 129 4 u else corr (129+i) 4 (corr 129 i u)

theorem standard_nat (i : ℕ) (f : Map T S) (u : Op S) :
    rest f (standard i u) = standard i (rest f u) := by
  unfold standard; split <;> simp only [corr_rest]

theorem d_cycle (d : Degree 129 u) (b : Reduced u) : Cycle 130 (diff u) :=
  ⟨d.diff,b.diff,diff_diff _⟩

def standardWitness (d : Degree 129 u) (b : Reduced u) (i : ℕ) (hi : i ≤ 129) :
    Witness i (diff u) where
  co := standard i u
  dim := by
    rw [standard]; split
    · subst i; exact corr_dim d (by decide : 4 ≤ 129)
    · rw [show 133+i=129+i+4 by omega]
      exact corr_dim (corr_dim d hi) (by omega)
  red := by rw [standard]; split <;> exact corr_red (by first | exact b | exact corr_red b _ _) _ _
  eq := by
    rw [standard,first]
    split
    · subst i; rw [(d_cycle d b).identity_sq,corr_diff d (by decide : 4 ≤ 129)]
    · rw [corr_diff (corr_dim d hi) (by omega : 4 ≤ 129+i),corr_diff d hi,
        show 129+i+1=130+i by omega]

def standardData (d : Degree 129 u) (b : Reduced u) : Data S :=
  ⟨diff u,d_cycle d b,standardWitness d b 0 (by decide),standardWitness d b 1 (by decide),
    standardWitness d b 2 (by decide)⟩

theorem standard_exact (d : Degree 129 u) (b : Reduced u) :
    cls (standardData d b).theta = 0 := by
  let t := standardData (free_dim 129) (free_red 129)
  let f := describe d b
  have z := forms_starts 129 138 (by decide : 137 < 138) t.theta_cycle
  have g : (t.pre f).theta = (standardData d b).theta := by
    have H : rest f (free 129) = u := describe_free d b
    have D : rest f (diff (free 129)) = diff u := by rw [rest_diff,H]
    have E (a b : Op S) (ha : Cycle 130 a) (hb : Cycle 130 b) (e : a=b) :
        Z ha = Z hb := by subst b; rfl
    unfold Data.theta
    rw [E _ _ (t.pre f).cycle (standardData d b).cycle D]
    simp only [Data.pre,t,standardData,Witness.pre,standardWitness,standard_nat,H]
  rw [← g,← Data.theta_nat,← res_cls,z,map_zero]

theorem Data.exact_input (t : Data S) (e : cls t.val = 0) :
    ∃ a b c, Cycle 133 a ∧ Cycle 134 b ∧ Cycle 135 c ∧
      cls t.theta = op S 133 4 (cls a) + op S 134 3 (cls b) + op S 135 2 (cls c) := by
  obtain ⟨z,dz,rz,ez⟩ := primitive (n := 129) t.cycle.dim t.cycle.red e
  let w := standardData dz rz
  have G := t.change w ez.symm
  have H : cls w.theta = 0 := standard_exact dz rz
  rw [H,add_zero] at G
  exact ⟨_,_,_,t.a.together w.a ez.symm,t.b.together w.b ez.symm,t.c.together w.c ez.symm,G⟩

end Theta

end Barratt.Sym

end
