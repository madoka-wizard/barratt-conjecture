import Barratt.Steenrod.Exact

/-! Additive induction on elements of a free module, using the
actions on the specified homogeneous generators. -/
noncomputable section
namespace Barratt.Steen
open AS

namespace Free
open Space
variable {U V W : Type} [AddCommGroup U] [Module F₂ U]
  [AddCommGroup V] [Module F₂ V] [AddCommGroup W] [Module F₂ W]
variable {D : Action U} {E : Action V} {F : Action W} {x y : U} {p q : ℕ → U}
variable {l f r : Frame} {g : ℕ × ℕ} {u z : Pack}
variable {b : Book} {t d n m a i j k v w N : ℕ}


def point (i : ℕ) (x : A) : Pack := fun j => if i = j then x else 0
theorem point_zero (i : ℕ) : point i 0 = 0 := by funext j; simp [point]
theorem point_add (i : ℕ) (x y : A) : point i (x+y) = point i x + point i y := by
  funext j; simp only [point,Pi.add_apply]; split <;> simp

theorem point_basis (i : ℕ) : point i (gen 64) = basis i := by
  induction i with
  | zero =>
    funext j
    cases j with
    | zero => rfl
    | succ j => simp [point,basis,join]
  | succ i ih =>
    rw [basis,← ih]
    funext j
    cases j with
    | zero => simp [point,join]
    | succ j => simp [point,join]

theorem point_sq (hg : l[i]? = some g) (a t : ℕ) (u : A) :
    (system l).sq t a (point i u) = point i ((line 64).sq (t-g.1) a u) := by
  funext j
  change (strand l j).sq t a (point i u j) = _
  rw [point,point]
  split
  · subst j; rw [strand,hg]; rfl
  exact map_zero _

theorem point_run (hg : l[i]? = some g) (w : List ℕ) :
    (system l).run g.1 w (basis i) = point i (Sym.Index.atom 64 w) := by
  rw [← point_basis,← run_gen]
  induction w with
  | nil => rfl
  | cons a w ih => rw [Action.run_cons,Action.run_cons,ih,point_sq hg,
      Nat.add_sub_cancel_left,zero_add]

theorem inside (h : u ∈ (system l).part t) (hg : l[i]? = some g) :
    u i ∈ ((line 64).shift g.1).part t := by
  have y := Action.mem_family.mp h i
  rwa [strand,hg] at y

theorem outside (h : u ∈ (system l).part t) (hi : l.length ≤ i) : u i = 0 := by
  have y := Action.mem_family.mp h i
  rw [strand,List.getElem?_eq_none hi] at y
  exact (Submodule.mem_bot _).mp y

theorem expand (h : u ∈ (system l).part t) :
    u = ∑ i ∈ Finset.range l.length, point i (u i) := by
  funext i
  by_cases e : i < l.length
  · simp [Finset.sum_apply,point,e]
  simp [Finset.sum_apply,point,e,outside h (i := i) (by omega)]

theorem generate (e : t < 64) (hu : u ∈ (system l).part t) {P : Pack → Prop}
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (step : ∀ i g, l[i]? = some g → ∀ w : List ℕ, Sym.Index.Valid 64 w →
      g.1+w.sum = t → P ((system l).run g.1 w (basis i))) : P u := by
  classical
  rw [expand hu]
  apply Finset.sum_induction _ _ add zero
  intro i hi
  have hi' := Finset.mem_range.mp hi
  let g := l[i]
  have hg : l[i]? = some g := List.getElem?_eq_getElem hi'
  have r := inside hu hg
  rw [Action.shift] at r
  by_cases q : g.1 ≤ t
  · simp only [if_pos q] at r
    obtain ⟨x,hx,ex⟩ := r
    rw [← ex]
    apply Sym.Index.induct_atoms (n := 64) (k := 64+(t-g.1)) (P := fun x => P (point i x))
      (by rw [point_zero]; exact zero) (by
        intro a b ha hb; rw [point_add]; exact add _ _ ha hb) _ (by omega) hx
    intro w hw ew
    rw [← point_run hg]
    exact step _ _ hg _ hw (by omega)
  simp only [if_neg q,Submodule.mem_bot] at r
  rw [r,point_zero]; exact zero

end Free

end Barratt.Steen

end

/-! Finite pieces of projective resolutions. Kernel pieces above the
working bound are left unrestricted. -/
noncomputable section
namespace Barratt.Steen
open AS

variable {U V W : Type} [AddCommGroup U] [Module F₂ U]
  [AddCommGroup V] [Module F₂ V] [AddCommGroup W] [Module F₂ W]
variable {D : Action U} {E : Action V} {F : Action W} {x y : U}
variable {b : Book} {t d n m a i j k v w N : ℕ} {u z : List ℕ}
variable {l r f : Frame} {g : ℕ × ℕ} {u₁ u₂ : Free.Pack}

open Free

namespace Map

def ident (D : Action U) (N : ℕ) : Map D D N where
  lin _ := LinearMap.id
  send _ h := h
  sq _ _ := rfl

def Onto (p : Map D E N) := ∀ {t}, t ≤ N → ∀ y ∈ E.part t,
  ∃ x ∈ D.part t, p.lin t x = y

def ker (p : Map D E N) : Action U where
  part t := if t ≤ N then D.part t ⊓ LinearMap.ker (p.lin t) else D.part t
  sq := D.sq
  idSq := by
    intro n x h
    apply D.idSq
    split at h
    · exact h.1
    exact h
  raise := by
    intro t x h i
    have q : x ∈ D.part t := by split at h; exact h.1; exact h
    split
    · rename_i e
      rw [if_pos (show t ≤ N by omega)] at h
      have v : p.lin t x = 0 := h.2
      exact ⟨D.raise q _,show p.lin _ _ = 0 by rw [p.sq e q,v,map_zero]⟩
    exact D.raise q _
  relation := by
    intro n x h a c e
    apply D.relation _ e
    split at h
    · exact h.1
    exact h

theorem mem_ker (p : Map D E N) (e : t ≤ N) :
    x ∈ p.ker.part t ↔ x ∈ D.part t ∧ p.lin t x = 0 := by
  simp only [ker,if_pos e,Submodule.mem_inf,LinearMap.mem_ker]

theorem same (h : Good b N) (p q : Map (system l) D N)
    (s : ∀ i g, l[i]? = some g → g.1 ≤ N → p.lin g.1 (basis i) = q.lin g.1 (basis i))
    (e : t ≤ N) (hu : u₁ ∈ (system l).part t) : p.lin t u₁ = q.lin t u₁ := by
  apply generate (P := fun x => p.lin t x = q.lin t x) (e.trans_lt h.bound) hu
  · rw [map_zero,map_zero]
  · intro x y hx hy; rw [map_add,map_add,hx,hy]
  intro i g hg w _ ew
  subst t
  have r := basis_mem h hg (by omega)
  rw [p.run r e,q.run r e,s _ _ hg (by omega)]

theorem projective (h : Good b N) (p : Map D E N) (hp : p.Onto) (q : Map (system l) E N) :
    ∃ r : Map (system l) D N, ∀ {t}, t ≤ N → ∀ x ∈ (system l).part t,
      p.lin t (r.lin t x) = q.lin t x := by
  have ex (i : ℕ) : ∃ x, ∀ g, l[i]? = some g → x ∈ D.part g.1 ∧
      (g.1 ≤ N → p.lin g.1 x = q.lin g.1 (basis i)) := by
    cases e : l[i]? with
    | none => exact ⟨0,fun _ h => by contradiction⟩
    | some g =>
      by_cases r : g.1 ≤ N
      · obtain ⟨x,hx,ex⟩ := hp r _ (q.send r (basis_mem h e r))
        exact ⟨x,by rintro _ a; cases a; exact ⟨hx,fun _ => ex⟩⟩
      exact ⟨0,by rintro _ a; cases a; exact ⟨Submodule.zero_mem _,fun k => (r k).elim⟩⟩
  choose v hv using ex
  have fit : Fits D l v := fun i g e => (hv i g e).1
  let r := lift h fit
  refine ⟨r,?_⟩
  intro t e x hx
  apply same h (r.then p) q _ e hx
  intro i g hg a
  change p.lin _ ((lift h fit).lin _ _) = _
  rw [lift_basis h fit hg a]
  exact (hv i g hg).2 a

end Map

structure Short (i : Map D E N) (p : Map E F N) : Prop where
  inj : ∀ {t x}, t ≤ N → x ∈ D.part t → i.lin t x = 0 → x = 0
  surj : p.Onto
  exact : ∀ {t}, t ≤ N → ∀ y ∈ E.part t,
    p.lin t y = 0 ↔ ∃ x ∈ D.part t, i.lin t x = y

def Between (a : ℕ × ℕ) (l : Frame) := ∀ g ∈ l, a.1 ≤ g.1 ∧ g.1 ≤ a.2

def Resolved (N : ℕ) : List (ℕ × ℕ) → {U : Type} → [AddCommGroup U] → [Module F₂ U] →
    Action U → Prop
  | [], _, _, _, _ => True
  | c::cs, _, _, _, D => ∃ l, Between c l ∧
    ∃ p : Map (system l) D N, p.Onto ∧ Resolved N cs p.ker

end Barratt.Steen

end
