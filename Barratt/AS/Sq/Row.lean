import Barratt.AS.CellSizes
import Barratt.Hit.Edge

/-! Computing the first possible positive square on a smash product. -/
noncomputable section
namespace Barratt.AS

open Red
variable {D E : Based} {n m k l p : ℕ} {u : Red D F₂ n} {v : Red E F₂ m}
  {a : Red D F₂ k} {b : Red E F₂ l}

def TrivialBelow (u : Red D F₂ n) (p : ℕ) :=
  ∀ i, 0 < i → i < p → value (u.square i).co = 0

def SqFour (u : Red D F₂ n) (a : Red D F₂ k) :=
  TrivialBelow u 4 ∧ value (u.square 4).co = value a.co

theorem TrivialBelow.mono (h : TrivialBelow u p) (e : k ≤ p) : TrivialBelow u k :=
  fun i hi hi' => h i hi (hi'.trans_le e)

theorem TrivialBelow.pre (h : TrivialBelow u p) (f : E.Map D) : TrivialBelow (Red.pre f u) p := by
  intro i hi hi'
  rw [← square_pre,← back_value,h _ hi hi',map_zero]

theorem SqFour.pre (h : SqFour u a) (f : E.Map D) : SqFour (Red.pre f u) (Red.pre f a) := by
  refine ⟨h.1.pre f,?_⟩
  rw [← square_pre,← back_value,h.2,back_value]; rfl

variable [CompactSpace D.carrier] [T2Space D.carrier]
attribute [local instance] Based.susp_compact Based.susp_t2 Based.sus_compact Based.sus_t2

theorem TrivialBelow.sus (h : TrivialBelow u p) : TrivialBelow u.sus p := by
  intro i hi hi'
  rw [sq_sus]
  exact (u.square i).sus_zero_value (h i hi hi')

theorem TrivialBelow.susp (h : TrivialBelow u p) (r : ℕ) : TrivialBelow (u.susp r) p := by
  intro i hi hi'
  rw [sq_susp]
  exact (u.square i).susp_zero_value (h i hi hi') r

theorem SqFour.susp (h : SqFour u a) (r : ℕ) : SqFour (u.susp r) (a.susp r) := by
  refine ⟨h.1.susp r,?_⟩
  rw [sq_susp]
  exact (u.square 4).susp_value a h.2 r

variable [CompactSpace E.carrier] [T2Space E.carrier]

theorem TrivialBelow.smash (h : TrivialBelow u p) (g : TrivialBelow v p) :
    TrivialBelow (u.smash v) p := by
  intro i hi hi'
  rw [Red.cartan]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_range] at hj
  by_cases e : j = 0
  · exact smash_zero_r _ _ (g _ (by omega) (by omega))
  · exact smash_zero_l _ _ (h _ (by omega) (by omega))

theorem TrivialBelow.coproduct (h : TrivialBelow u 4) (g : TrivialBelow v 4) :
    value ((u.smash v).square 4).co =
      value (u.smash (v.square 4)).co + value ((u.square 4).smash v).co := by
  rw [Red.cartan,Finset.sum_range_succ,Finset.sum_range_succ']
  have hz : (∑ j ∈ Finset.range 3, value ((u.square (j+1)).smash
      (v.square (4-(j+1)))).co) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases hj' : j = 0
    · exact smash_zero_r _ _ (g _ (by omega) (by omega))
    · exact smash_zero_l _ _ (h _ (by omega) (by omega))
  rw [hz,zero_add,Nat.sub_zero,Nat.sub_self]
  exact congrArg₂ (· + ·)
    (smash_value_l _ _ u (by rw [square_zero])) (smash_value_r _ _ v (by rw [square_zero]))

theorem SqFour.smash_l (h : SqFour u a) (g : TrivialBelow v 5) :
    SqFour (u.smash v) (a.smash v) := by
  have e := g.mono (show 4 ≤ 5 from by decide)
  refine ⟨h.1.smash e,?_⟩
  rw [h.1.coproduct e,smash_zero_r _ _ (g 4 (by decide) (by decide)),zero_add]
  exact smash_value_l _ _ _ h.2

theorem SqFour.smash_r (h : SqFour v b) (g : TrivialBelow u 5) :
    SqFour (u.smash v) (u.smash b) := by
  have e := g.mono (show 4 ≤ 5 from by decide)
  refine ⟨e.smash h.1,?_⟩
  rw [e.coproduct h.1,smash_zero_l _ _ (g 4 (by decide) (by decide)),add_zero]
  exact smash_value_r _ _ _ h.2

end Barratt.AS

end

/-! A class of degree one lifting to coefficients modulo four has
zero cup square modulo two. The primitive records the carry bit. -/
noncomputable section
namespace Barratt.AS
open Filter Set Topology

def carry (a : ZMod 4) : F₂ := (a.val / 2 : ℕ)

theorem carry_sum : ∀ a b c : ZMod 4, b - (c - a) = 0 →
    modTwo a * modTwo b = carry b - (carry c - carry a) := by decide

variable {X : Type} [TopologicalSpace X] {u : Co X F₂} {a : Co X (ZMod 4)}

theorem exact_degree_one (h : Len 2 u) (ha : Closed a) (he : Null (coeff modTwo a - u)) :
    Exact (cup u u) := by
  let w := part 2 (carry ∘ a)
  refine ⟨w,fun x => ?_⟩
  obtain ⟨S,hS,hs⟩ := ha x
  obtain ⟨T,hT,ht⟩ := he x
  refine ⟨S ∩ T,inter_mem hS hT,fun l hl => ?_⟩
  by_cases e : l.length = 3
  case neg => exact ((cup_len_aux 1 1 h h).sub (part_len 2 (carry ∘ a)).d) l e
  obtain ⟨p,q,r,rfl⟩ : ∃ p q r, l = [p,q,r] := by
    rcases l with _|⟨p,_|⟨q,_|⟨r,_|⟨s,t⟩⟩⟩⟩ <;> simp_all only [List.length_cons,
      List.length_nil,Nat.succ.injEq,reduceCtorEq]
    exact ⟨p,q,r,rfl⟩
  have ep : u [p,q] = modTwo (a [p,q]) := (sub_eq_zero.mp (ht [p,q] (by
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨(hl p (by simp)).2,(hl q (by simp)).2⟩))).symm
  have eq : u [q,r] = modTwo (a [q,r]) := (sub_eq_zero.mp (ht [q,r] (by
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨(hl q (by simp)).2,(hl r (by simp)).2⟩))).symm
  have ec := hs [p,q,r] (fun y hy => (hl y hy).1)
  simp only [d_cons,d_nil,front_apply,sub_zero] at ec
  rw [Pi.sub_apply,sub_eq_zero]
  simp only [cup_cons,cup_nil,front_apply,h [p] (by simp),h [p,q,r] (by simp),
    zero_mul,zero_add,add_zero,d_cons,d_nil,sub_zero,ep,eq]
  exact carry_sum _ _ _ ec

variable {D : Based}

theorem Bock.low {u : Red D F₂ 1} {v : Co D.carrier F₂}
    (h : Bock D u.co v) : TrivialBelow u 5 := by
  obtain ⟨a,b,_,_,ha,he,_⟩ := h
  intro i hi _
  rcases eq_or_lt_of_le (show 1 ≤ i from hi) with rfl|hi'
  · rw [Red.square_top,zero_value]
    apply exact_degree_one u.dim (a := coeff (red (ZMod 4)) a)
    · have h' := ha.coeff (red (ZMod 4))
      have hz : ∀ t : ZMod 4, 4 • t = 0 := by decide
      rw [coeff_sub,coeff_d,coeff_nsmul,show 4 • coeff (red (ZMod 4)) b = 0 from
        funext fun _ => hz _,sub_zero] at h'
      exact h'
    · rw [coeff_comp,show modTwo.comp (red (ZMod 4)) = red F₂ from Subsingleton.elim _ _]
      exact he
  · change value (sq 1 i _) = _
    rw [sq_unstable hi',map_zero]

theorem Oriented.low_squares (l : Oriented F₂) : TrivialBelow l.j 5 :=
  Bock.low l.moore

end Barratt.AS

end

/-! The three contributions to the square of cabb. -/
noncomputable section
namespace Barratt.AS

open Hit Red
attribute [local instance] Y_compact Y_t2 top_compact top_t2 Based.smash_compact Based.smash_t2

variable {X : Type} [TopologicalSpace X]

theorem sub_value_two (u v : Co X F₂) : value u - value v = value u + value v := by
  rw [← map_sub,sub_two,map_add]

structure SquareLetters (l : Letters F₂) : Prop where
  lower : SqFour l.a l.c
  upper : SqFour l.b l.d
  last : TrivialBelow l.c 5

namespace Letters
variable (l : Letters F₂)

def edgeClass := l.ccbb.diff (l.cadb.diff l.cabd)

theorem left_square (h : SquareLetters l) :
    value ((l.b.smash l.a).square 4).co =
      value (l.b.smash l.c).co - value (l.d.smash l.a).co := by
  rw [h.upper.1.coproduct h.lower.1,sub_value_two]
  exact congrArg₂ (· + ·) (smash_value_r _ _ _ h.lower.2) (smash_value_l _ _ _ h.upper.2)

theorem edge_square (h : SquareLetters l) :
    value (l.cabb.square 4).co = value l.edgeClass.co := by
  have g : SqFour (l.bY.smash l.c) (l.dY.smash l.c) := (h.upper.pre q).smash_l h.last
  have r := (h.upper.1.smash h.lower.1).coproduct g.1
  unfold cabb
  rw [r,smash_value_r _ _ _ g.2,smash_sub_l _ _ _ _ (l.left_square h)]
  unfold edgeClass ccbb cadb cabd
  simp only [diff_co,sub_two,map_add,sub_value_two]
  abel

end Letters
end Barratt.AS

namespace Barratt.Hit.Extension
open AS

attribute [local instance] Y_compact Y_t2 top_compact top_t2 Based.smash_compact Based.smash_t2

variable {k : ℕ} (f : Extension k) (v : Oriented F₂)

theorem edge_class : value (f.measure v.edgeClass) = value (f.edge v) := by
  have h := (v.ccbb.susp_diff (v.cadb.diff v.cabd) 4).chain
    ((Null.myself _).minus (v.cadb.susp_diff v.cabd 4))
  rw [sub_two (v.ccbb.susp 4).co,sub_two (v.cadb.susp 4).co] at h
  apply Null.eq_value
  rw [edge,measure,measure,measure,measure,← pull_add,← pull_add,← pull_sub]
  exact h.pull f.window.run.f.continuous

theorem edge_exact (h : SquareLetters v.toLetters) : Exact (f.edge v) := by
  have e := (v.cabb.susp 4).square_pull_exact f.window.run (f.low_reading v.cabb) 4
  rw [← zero_value,← back_value,Red.sq_susp,
    Red.susp_value _ _ (v.edge_square h) 4,back_value] at e
  rw [← zero_value,← f.edge_class]
  exact e

theorem four_ne_of_squares (h : SquareLetters v.toLetters) : Actual.x ^ 4 ≠ 1 := by
  intro hx
  obtain ⟨e⟩ := extend (k := 2) hx
  apply e.forced v 1 rfl (by decide) (by decide)
  rw [← zero_value,e.defect_value,two_zero,sub_zero]
  exact zero_value.mpr (e.edge_exact v h)

end Barratt.Hit.Extension

end
