import Barratt.Sym.Q.BridgeExact

/-! Coordinates of a normalized mixed class and the transposition
of its two factors. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


variable {ι : Type} [Fintype ι]

theorem cross_swap {u : Op S} {v : Op T} (h : Cycle p u) (g : Cycle q v) :
    cls (rest (swap T S) (cross u v)) = cls (cross v u) := by
  rw [cross,rest_mult]
  exact (h.rest (right T S)).commute (g.rest (left T S))

namespace Table
variable (b : Table S ι r)

theorem mixed_matrix (cs : Clean S) {u : Op (prod S S)} (h : Trim r u) :
    ∃ M, b.Supported r M ∧ cls u = cls (combine M b.tensors) := by
  obtain ⟨v,hv,gv,rv,ev⟩ := b.mixed cs le_rfl h.toCycle h.l (by rw [h.r',map_zero])
  have C (i : ι) : Cycle (r-b.wt i) (v i) :=
    ⟨(hv i).deg (by have := b.small i; omega),rv i,gv i⟩
  choose c hc ec using fun i => b.span (Nat.sub_le r (b.wt i)) (C i)
  refine ⟨fun i j => c j i,fun i j e => hc j i (by have := b.small j; omega),?_⟩
  rw [ev,tensors_pack,pack,pack,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Cycle.change_cross cs cs (C j) (b.weigh_cycle (hc j)) (b.cycle j) (b.cycle j)
    ((ec j).trans (b.weigh_cls _).symm) rfl

theorem swap_matrix (M : ι → ι → F₂) :
    res (swap S S) (cls (combine M b.tensors)) =
      cls (combine (fun i j => M j i) b.tensors) := by
  rw [combine_flip]
  simp only [combine,map_sum,map_smul,res_cls,tensors,cross_swap (b.cycle _) (b.cycle _)]

theorem symmetric_matrix (cs : Clean S) {u : Op (prod S S)} (h : Trim r u)
    (e : cls u = cls (rest (swap S S) u)) :
    ∃ M, b.Supported r M ∧ (∀ i j, M i j = M j i) ∧ cls u = cls (combine M b.tensors) := by
  obtain ⟨M,hm,em⟩ := b.mixed_matrix cs h
  rw [← res_cls,em,b.swap_matrix] at e
  exact ⟨M,hm,b.tensors_symmetric cs hm (rev_add.mpr e),em⟩

theorem weigh_cross (c e : ι → F₂) :
    cross (b.weigh c) (b.weigh e) = combine (fun i j => c i * e j) b.tensors := by
  rw [cross,weigh,weigh,rest_sum,rest_sum,mult_sum_right]
  simp only [mult_sum,rest_smul,mult_scale,combine,tensors,cross]

end Table

end Barratt.Sym

end

/-! Generators for mixed classes and for the invariant subspace
under interchange of factors. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


namespace Trim

variable {u : Op (prod S S)} {P : Classes (prod S S) → Prop}

theorem generate (c : Table.Clean S) (f : FiniteType S) (b : Starts S d) (h : Trim r u)
    (hz : P 0) (ha : ∀ {x y}, P x → P y → P (x+y))
    (cross : ∀ p q, d ≤ p → d ≤ q → p+q = r → ∀ v w : Op S, Cycle p v → Cycle q w →
      P (cls (Sym.cross v w))) : P (cls u) := by
  obtain ⟨ι,_,⟨t⟩⟩ := f.table r
  obtain ⟨M,hM,eM⟩ := t.mixed_matrix c h
  have H : AddClosed (fun z => P (cls z)) :=
    ⟨by rw [map_zero]; exact hz,by intro _ _ e g; rw [map_add]; exact ha e g⟩
  rw [eM]
  apply H.total
  intro j _
  apply H.total
  intro i _
  by_cases e : t.wt i + t.wt j = r
  · exact H.scale (cross _ _ (t.weight b i) (t.weight b j) e _ _ (t.cycle i) (t.cycle j)) _
  · rw [hM i j e,zero_smul]; exact H.zero

theorem generate_fixed (c : Table.Clean S) (f : FiniteType S) (b : Starts S d) (h : Trim r u)
    (e : cls u = cls (rest (Sym.swap S S) u))
    (hz : P 0) (ha : ∀ {x y}, P x → P y → P (x+y))
    (diag : ∀ p, d ≤ p → p+p = r → ∀ v : Op S, Cycle p v → P (cls (Sym.cross v v)))
    (off : ∀ p q, d ≤ p → d ≤ q → p+q = r → ∀ v w : Op S, Cycle p v → Cycle q w →
      P (cls (Sym.cross v w + Sym.cross w v))) : P (cls u) := by
  obtain ⟨ι,_,⟨t⟩⟩ := f.table r
  obtain ⟨M,hM,sM,eM⟩ := t.symmetric_matrix c h e
  have H : AddClosed (fun z => P (cls z)) :=
    ⟨by rw [map_zero]; exact hz,by intro _ _ e g; rw [map_add]; exact ha e g⟩
  rw [eM]
  apply H.square (fun i j => M i j • t.tensors i j)
  · intro i
    by_cases q : t.wt i + t.wt i = r
    · exact H.scale (diag _ (t.weight b i) q _ (t.cycle i)) _
    · rw [hM i i q,zero_smul]; exact H.zero
  · intro i j
    rw [← sM i j,← smul_add]
    by_cases q : t.wt i + t.wt j = r
    · exact H.scale (off _ _ (t.weight b i) (t.weight b j) q _ _ (t.cycle i) (t.cycle j)) _
    · rw [hM i j q,zero_smul]; exact H.zero

end Trim

end Barratt.Sym

end

/-! No nonzero diagonal square belongs to the image of symmetrization. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


namespace Table
variable {ι : Type} [Fintype ι] (b : Table S ι r) {x : Op S}

theorem diagonal_zero (cs : Clean S) {M : ι → ι → F₂} (h : b.Supported r M)
    (g : Cycle p x) (ep : p+p=r)
    (e : cls (combine M b.tensors) + cls (combine (fun i j => M j i) b.tensors) +
      cls (cross x x) = 0) : cls x = 0 := by
  obtain ⟨c,hc,ec⟩ := b.span (by omega) g
  rw [← b.weigh_cls] at ec
  have E := Cycle.change_cross cs cs g (b.weigh_cycle hc) g (b.weigh_cycle hc) ec ec
  rw [E,b.weigh_cross] at e
  have H := b.tensors_indep cs ((h.add h.flip).add (b.supported_prod hc hc ep))
    (by rw [combine_add,combine_add,map_add,map_add,e])
  have Z (i : ι) : c i = 0 := by
    have I := H i i
    change M i i + M i i + c i * c i = 0 at I
    have R : M i i + M i i = 0 := by rcases binary (M i i) with e|e <;> rw [e] <;> decide
    rw [R,zero_add] at I
    exact (mul_eq_zero.mp I).elim id id
  rw [ec,b.weigh_cls]; simp only [Z,zero_smul,Finset.sum_const_zero]

end Table

theorem Ordered.diagonal_zero {x y : Op S} (cs : Table.Clean S) (fs : FiniteType S)
    (g : Starts S d) (a : Law S) (l : r < 3*d) (h : Ordered S d r y)
    (c : Cycle p x) (ep : p+p=r) (e : cls (a.cop y) + cls (cross x x) = 0) : cls x = 0 := by
  obtain ⟨ι,_,⟨b⟩⟩ := fs.table r
  have t : Exterior S d r (fun _ => True) :=
    ⟨⟨trivial,fun _ _ => trivial⟩,fun _ _ _ => trivial,fun _ _ _ _ _ => trivial,fun _ _ _ _ _ _ => trivial⟩
  obtain ⟨M,hm,_,em⟩ := t.coordinates cs b h
  rw [a.cop_congr em,a.cop_cups cs fs g l b hm] at e
  exact b.diagonal_zero cs hm c ep e

end Barratt.Sym

end
