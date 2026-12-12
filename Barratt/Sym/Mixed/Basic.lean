import Barratt.Sym.Kunneth

/-! The mixed summand vanishes below the sum of connectivities. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Table
variable {S T U : Obj} {X Y ι : Type} [Fintype ι] {n m k : ℕ}
variable (b : Table T ι m)

variable {b}

theorem mixed (b : Table T ι m) (ht : Clean T) (hn : n ≤ m)
    {u : Op (prod S T)} (h : Cycle n u) (g : rest (axis S T) u = 0)
    (e : cls (rest (other S T) u) = 0) :
    ∃ v : ι → Op S, (∀ a, Grade (n+1) (b.wt a) (v a)) ∧ (∀ a, diff (v a) = 0) ∧
      (∀ a, Reduced (v a)) ∧ cls u = cls (b.pack v) := by
  obtain ⟨v,hv,gv,ev⟩ := b.expand ht hn h g
  let f := (right S T).then (other S T)
  have he : b.pack (fun i => splitBase (v i)) = b.pack v + rest f (b.pack v) := by
    have t : (fun i => splitBase (v i)) = v + (fun i => rest (Map.zero S S) (v i)) := rfl
    rw [t,pack_add,pack,pack,rest_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by rw [cross,cross,rest_mult]; rfl
  refine ⟨fun i => splitBase (v i),fun i => (hv i).add ((hv i).rest _),?_,fun i => split_red _,?_⟩
  · intro i
    change diff (splitBase (v i)) = 0
    rw [diff_split,gv,splitBase,rest_zero,add_zero]
  · rw [he,map_add,← res_cls,← ev,res_cls]
    unfold f; rw [← rest_rest]
    rw [← res_cls,e,map_zero,add_zero]

end Table

def Starts (S : Obj) (p : ℕ) : Prop :=
  ∀ {i} {u : Op S}, i < p → Cycle i u → cls u = 0

namespace Table

variable {S T U : Obj} {X Y ι : Type} [Fintype ι] {n m k : ℕ}
variable (b : Table T ι m)

theorem weight (hs : Starts T k) (a : ι) : k ≤ b.wt a := by
  classical
  by_contra! h
  have g : cls (b.cell a) = 0 := hs h (b.cycle a)
  have e := b.indep (d := b.wt a) (fun j => if a = j then 1 else 0)
    (fun j hj => if_neg (by rintro rfl; contradiction)) (by simp [ite_smul,g]) a
  simp at e

theorem cross_boundary {u : Op S} {v : Op T} (hs : Clean S)
    (h : Cycle n u) (g : Cycle k v) (e : cls u = 0) : cls (cross u v) = 0 := by
  obtain ⟨w,hw,_,rfl⟩ := red_primitive hs h.dim h.red e
  exact zero_cls.mpr ⟨cross w v,diff_cross hw g⟩

theorem mixed_lower (b : Table T ι m) (hs : Clean S) (ht : Clean T)
    {p q : ℕ} (a : Starts S p) (c : Starts T q) (hn : n ≤ m) (hl : n < p+q)
    {u : Op (prod S T)} (h : Cycle n u) (g : rest (axis S T) u = 0)
    (e : cls (rest (other S T) u) = 0) : cls u = 0 := by
  obtain ⟨v,hv,gv,rv,ev⟩ := b.mixed ht hn h g e
  rw [ev,pack,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have ge := b.weight c i
  rcases (hv i).cases with hx|⟨j,hj,h⟩
  · rw [hx,zero_cross,map_zero]
  have z : Cycle j (v i) := ⟨h,rv i,gv i⟩
  exact cross_boundary hs z (b.cycle i) (a (by omega) z)

end Table

end Barratt.Sym
