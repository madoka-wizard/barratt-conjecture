import Barratt.Sym.Mixed.Basic

/-! Finiteness in each degree for cochain objects. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U : Obj} {X Y : Type} {u v w : Op S} {n m i j : ℕ}

def FiniteType (S : Obj) := ∀ (X : Type) [Finite X], Finite (S.el X)

theorem FiniteType.prod (h : FiniteType S) (g : FiniteType T) :
    FiniteType (Sym.prod S T) := by
  intro X i; have := h X; have := g X
  change Finite (S.el X × T.el X)
  infer_instance

theorem FiniteType.path (h : FiniteType S) : FiniteType (Sym.path S) :=
  fun X _ => h (Option X)

theorem FiniteType.loop (h : FiniteType S) : FiniteType (Sym.loop S) := by
  intro X i
  have := h.path X
  exact Finite.of_injective (fun z : (Sym.loop S).el X => z.1) Subtype.val_injective

theorem finite_forms (n : ℕ) : FiniteType (forms n) := by
  intro X i
  apply Finite.of_injective (fun z : (forms n).el X => fun f : Fin (n+1) → X => z.1 (List.ofFn f))
  intro u v e
  apply Subtype.ext
  funext l
  by_cases h : l.length = n+1
  · have t : ∀ (k : ℕ) (f : Fin k → X), k = n+1 →
        u.1 (List.ofFn f) = v.1 (List.ofFn f) := by
      intro k f hk
      subst k
      exact congrFun e f
    simpa using t _ l.get h
  · rw [u.2 l h,v.2 l h]

theorem finite_K (n : ℕ) : FiniteType (K n) := by
  intro X i
  letI : Finite (Form X n) := finite_forms n X
  exact Finite.of_injective (fun z : (K n).el X => (⟨z.1,z.2.1⟩ : (forms n).el X))
    fun _ _ e => Subtype.ext (congrArg (fun z : Form X n => z.1) e)

theorem finite_cycle (h : FiniteType S) (n : ℕ) : Finite {x : Op S // Cycle n x} := by
  have := h (Fin (n+1))
  apply Finite.of_injective (fun z : {x : Op S // Cycle n x} => z.1 (n+1))
  intro u v e
  apply Subtype.ext
  funext j x
  by_cases g : j = n+1
  · subst j; exact congrFun e x
  rw [u.2.dim.grade (i := 0) rfl _ (Or.inr g),v.2.dim.grade (i := 0) rfl _ (Or.inr g)]

theorem finite_group (h : FiniteType S) (n : ℕ) : Finite (group S n) := by
  have := finite_cycle h n
  apply Finite.of_surjective
    (fun z : {x : Op S // Cycle n x} => (⟨cls z.1,z.2.mem⟩ : group S n))
  rintro ⟨y,v,hv,rfl⟩
  exact ⟨⟨v,hv⟩,rfl⟩

theorem clean_K (n : ℕ) : Table.Clean (K n) := by
  intro x
  apply Subtype.ext; funext l
  cases l with
  | nil => exact x.2.1.nil
  | cons y l => exact Fin.elim0 y

theorem clean_forms (n : ℕ) : Table.Clean (forms n) := by
  intro x
  apply Subtype.ext; funext l
  cases l with
  | nil => exact x.2.nil
  | cons y l => exact Fin.elim0 y

end Barratt.Sym

end

/-! Assemble finite bases one degree at a time. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T : Obj} {n m : ℕ}

structure Roster (T : Obj) (n : ℕ) where
  I : Type
  [fin : Fintype I]
  cell : I → Op T
  cycle : ∀ a, Cycle n (cell a)
  span : ∀ {u : Op T}, Cycle n u → ∃ c : I → F₂, cls u = ∑ a, c a • cls (cell a)
  indep : ∀ c : I → F₂, ∑ a, c a • cls (cell a) = 0 → ∀ a, c a = 0

attribute [instance] Roster.fin

theorem finite_roster (T : Obj) (n : ℕ) [Finite (group T n)] :
    Nonempty (Roster T n) := by
  classical
  let I := ↥(Module.Basis.ofVectorSpaceIndex F₂ (group T n))
  let b := Module.Basis.ofVectorSpace F₂ (group T n)
  letI : Fintype I := Fintype.ofFinite I
  have hv (i : I) : ∃ v, Cycle n v ∧ cls v = (b i).1 := (b i).2
  choose v h e using hv
  refine ⟨⟨I,v,h,?_,?_⟩⟩
  · intro u hu
    let x : group T n := ⟨_,hu.mem⟩
    refine ⟨b.equivFun x,?_⟩
    have g := congrArg (group T n).subtype (b.sum_equivFun x)
    rw [map_sum] at g
    simp only [map_smul,Submodule.subtype_apply] at g
    simp only [e]
    exact g.symm
  · intro c h
    apply Fintype.linearIndependent_iff.mp b.linearIndependent c
    apply (group T n).subtype_injective
    simpa only [map_sum,map_smul,map_zero,Submodule.subtype_apply,← e] using h

namespace Roster

abbrev All (v : ∀ n : ℕ, Roster T n) (m : ℕ) := Σ j : Fin (m+1), (v j.val).I
def cells (v : ∀ n : ℕ, Roster T n) (a : All v m) : Op T := (v a.1.val).cell a.2

theorem one_block (v : ∀ n : ℕ, Roster T n) (c : All v m → F₂) (i : Fin (m+1))
    (h : ∀ a, i.val ≠ a.1.val → c a = 0) :
    ∑ a, c a • cls (cells v a) = ∑ j, c ⟨i,j⟩ • cls ((v i.val).cell j) := by
  rw [Fintype.sum_sigma,Finset.sum_eq_single i]
  · rfl
  · intro k _ hk
    exact Finset.sum_eq_zero fun j _ => by
      rw [h ⟨k,j⟩ (fun e => hk (Fin.ext e.symm)),zero_smul]
  · simp

def table (v : ∀ n : ℕ, Roster T n) (m : ℕ) : Table T (All v m) m where
  wt a := a.1.val
  cell := cells v
  cycle a := (v a.1.val).cycle a.2
  small a := Nat.le_of_lt_succ a.1.isLt
  span := by
    intro n u hn hu
    obtain ⟨c,hc⟩ := (v n).span hu
    let d (a : All v m) := if e : a.1.val = n then c (e ▸ a.2) else 0
    have hd (a : All v m) (h : n ≠ a.1.val) : d a = 0 := dif_neg (Ne.symm h)
    refine ⟨d,hd,?_⟩
    rw [one_block v d ⟨n,by omega⟩ hd]
    simpa [d] using hc
  indep := by
    intro n c hc h a
    by_cases e : n = a.1.val
    · subst n
      rw [one_block v c a.1 hc] at h
      exact (v a.1.val).indep _ h a.2
    exact hc a e

end Roster

theorem FiniteType.table (h : FiniteType T) (m : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty (Table T ι m) := by
  haveI := finite_group h
  let v (n : ℕ) := Classical.choice (finite_roster T n)
  exact ⟨_,_,⟨Roster.table v m⟩⟩

end Barratt.Sym

end
