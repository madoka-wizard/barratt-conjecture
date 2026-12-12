import Barratt.Resolution.Shift
import Barratt.Steenrod.Verified
import Mathlib.Data.Set.Card

/-! The sphere calculation as an augmented free resolution.
Its shifts are used as the successive quotients of a finite filtration. -/
noncomputable section
namespace Barratt.Steen
open AS

variable {U V W : Type} [AddCommGroup U] [Module F₂ U]
  [AddCommGroup V] [Module F₂ V] [AddCommGroup W] [Module F₂ W]
variable {D : Action U} {E : Action V} {F : Action W} {x y : U}
variable {b : Book} {t d n m a i j k v w N : ℕ} {u z : List ℕ}
variable {l r f : Frame} {g : ℕ × ℕ} {u₁ u₂ : Free.Pack}

open Free
variable {ι : Map D E N} {π : Map E F N} {p : Map (system l) D N}
  {q : Map (system r) F N} {y' : V} {z' : W}

def trivialLine : Action F₂ where
  part d := if d = 0 then ⊤ else ⊥
  sq _ a := if a = 0 then LinearMap.id else 0
  idSq _ := rfl
  raise := by
    intro n x hx i
    by_cases q : i = 0
    · subst i; exact hx
    rw [if_neg q]; exact Submodule.zero_mem _
  relation := by
    intro n x _ a c h
    simp only [if_neg (show c ≠ 0 by omega),LinearMap.zero_apply,map_zero]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rw [if_neg (show a+c-i ≠ 0 by omega)]
    split <;> rfl

theorem trivial_at (t n : ℕ) (u : F₂) :
    u ∈ (trivialLine.shift t).part n ↔ n = t ∨ u = 0 := by
  rcases lt_trichotomy n t with q|q|q
  · rw [shift_zero _ q,Submodule.mem_bot]
    simp [q.ne]
  · subst n
    rw [shift_part _ le_rfl,Nat.sub_self]; simp [trivialLine]
  rw [shift_part _ q.le]
  simp [trivialLine,show n-t≠0 by omega,q.ne']

def Map.toKer (i : Map D E N) (p : Map E F N)
    (e : ∀ {t x}, t ≤ N → x ∈ D.part t → p.lin t (i.lin t x) = 0) : Map D p.ker N where
  lin := i.lin
  send h g := (p.mem_ker h).mpr ⟨i.send h g,e h g⟩
  sq h g := i.sq h g

namespace Cert

theorem fits_one : Fits trivialLine f0 (fun _ => 1) := by
  intro i g hg
  have h := List.mem_of_getElem? hg
  simp [f0] at h
  subst g; exact Submodule.mem_top

def aug := lift correct fits_one

theorem base_mem : basis 0 ∈ (system f0).part 0 :=
  basis_mem correct (g := (0,0)) (i := 0) rfl (by decide)

theorem base_one : aug.lin 0 (basis 0) = 1 :=
  lift_basis correct fits_one (g := (0,0)) (i := 0) rfl (by decide)

theorem aug_onto : aug.Onto := by
  intro t e u hu
  by_cases q : t = 0
  · subst t
    rcases Sym.binary u with rfl|rfl
    · exact ⟨0,Submodule.zero_mem _,map_zero _⟩
    exact ⟨_,base_mem,base_one⟩
  simp [trivialLine,q] at hu
  exact ⟨0,Submodule.zero_mem _,by rw [hu,map_zero]⟩

theorem aug_first {u : Pack} (hu : u ∈ aug.ker.part 0) : u = 0 := by
  rw [Map.mem_ker _ (by decide)] at hu
  have y (x : Pack) (h : x ∈ (system f0).part 0) (e : x ≠ 0) : x = emit book 0 f0 1 := by
    obtain ⟨v,hv,ev⟩ := emit_surj correct (by decide) h
    have d : size book 0 f0 = 1 := by decide +kernel
    rw [d,pow_one] at hv
    have g : v ≠ 0 := by
      rintro rfl; apply e; rw [← ev,(emit_binary ..).1]
    rwa [show v=1 by omega,eq_comm] at ev
  by_contra g
  have d : basis 0 ≠ 0 := fun h => one_ne_zero (base_one.symm.trans (by rw [h,map_zero]))
  have t := (y u hu.1 g).trans (y _ base_mem d).symm
  exact one_ne_zero (base_one.symm.trans ((congrArg (aug.lin 0) t.symm).trans hu.2))

theorem aug_d1 {t x} (e : t ≤ 58) (hx : x ∈ (system f1).part t) :
    aug.lin t (d1.lin t x) = 0 := by
  by_cases q : t = 0
  · subst t
    have p : size book 0 f1 = 0 := by decide +kernel
    obtain ⟨v,hv,rfl⟩ := emit_surj correct e hx
    rw [p,pow_zero] at hv
    rw [show v = 0 by omega,(emit_binary ..).1,map_zero,map_zero]
  have g := aug.send e (d1.send e hx)
  simpa [trivialLine,q] using g

def r1 := d1.toKer aug aug_d1

theorem onto1 : r1.Onto := by
  intro t e x hx
  by_cases q : t = 0
  · subst t; exact ⟨0,Submodule.zero_mem _,by rw [aug_first hx,map_zero]⟩
  exact exact0 e (by omega) ((aug.mem_ker e).mp hx).1

def r2 := d2.toKer r1 (fun {_ _} e hx =>
  (exact1 e _ (d2.send e hx)).mpr ⟨_,hx,rfl⟩)
def r3 := d3.toKer r2 (fun {_ _} e hx =>
  (exact2 e _ (d3.send e hx)).mpr ⟨_,hx,rfl⟩)

theorem onto2 : r2.Onto := by
  intro t e x hx
  rw [Map.mem_ker _ e] at hx
  exact (exact1 e x hx.1).mp hx.2

theorem onto3 : r3.Onto := by
  intro t e x hx
  rw [Map.mem_ker _ e] at hx
  exact (exact2 e x hx.1).mp hx.2

theorem sphere : Resolved 58 [(0,0),(1,32),(2,40),(3,48)] trivialLine := by
  simp only [Resolved]
  exact ⟨f0,by simp [Between,f0],aug,aug_onto,f1,ranges.1,r1,onto1,
    f2,ranges.2.1,r2,onto2,f3,ranges.2.2,r3,onto3,trivial⟩

end Cert

def bounds : List (ℕ × ℕ) := [(0,9),(1,41),(2,49),(3,57)]
theorem one_cell (e : t ≤ 9) : Resolved 58 bounds (trivialLine.shift t) := by
  have g := Cert.sphere.shifted Cert.correct t
  apply Resolved.weaken _ g
  simp [bounds]
  omega

end Barratt.Steen

end

/-! A one-dimensional quotient at the first possible degree of a
graded submodule. -/
noncomputable section
namespace Barratt.Steen
open AS

variable {U V W : Type} [AddCommGroup U] [Module F₂ U]
  [AddCommGroup V] [Module F₂ V] [AddCommGroup W] [Module F₂ W]
variable {D : Action U} {E : Action V} {F : Action W} {x y : U}
variable {b : Book} {t d n m a i j k v w N : ℕ} {u z : List ℕ}
variable {l r f : Frame} {g : ℕ × ℕ} {u₁ u₂ : Free.Pack}

variable {B C : Submodule F₂ U}

theorem separate (hx : x ≠ 0) : ∃ f : U →ₗ[F₂] F₂, f x = 1 := by
  obtain ⟨f,hf⟩ := extend_graph (fun y : U => fun c : F₂ => y = c • x)
    (zero_smul _ x).symm (by rintro _ _ _ _ rfl rfl; rw [add_smul]) (by
      intro c h
      rcases Sym.binary c with rfl|rfl
      · rfl
      · rw [one_smul] at h; exact (hx h.symm).elim)
  exact ⟨f,hf (one_smul _ x).symm⟩

namespace Action

def above (D : Action U) (t : ℕ) (B : Submodule F₂ U) : Action U where
  part n := if n < t then ⊥ else if n=t then D.part n ⊓ B else D.part n
  sq := D.sq
  idSq := by
    intro n x h
    split at h
    · rw [Submodule.mem_bot] at h; rw [h,map_zero]
    split at h
    · exact D.idSq h.1
    exact D.idSq h
  raise := by
    intro n x h i
    by_cases q : i = 0
    · subst i
      split at h
      · rw [Submodule.mem_bot] at h; rw [h,map_zero]; exact Submodule.zero_mem _
      · rename_i e; rw [if_neg (by omega : ¬ n+0 < t)]
        split at h
        · rename_i r; rw [D.idSq h.1,if_pos (show n+0=t by omega)]; exact h
        rw [D.idSq h,if_neg (show n+0≠t by omega)]; exact h
    by_cases r : n < t
    · rw [if_pos r,Submodule.mem_bot] at h; rw [h,map_zero]; exact Submodule.zero_mem _
    rw [if_neg r] at h
    rw [if_neg (by omega),if_neg (by omega)]
    split at h
    · exact D.raise h.1 _
    exact D.raise h _
  relation := by
    intro n x h a c e
    apply D.relation _ e
    split at h
    · rw [Submodule.mem_bot] at h; rw [h]; exact Submodule.zero_mem _
    split at h
    · exact h.1
    exact h

theorem mem_above : x ∈ (D.above t B).part n ↔
    x ∈ D.part n ∧ (n<t → x=0) ∧ (n=t → x ∈ B) := by
  simp only [above]
  rcases lt_trichotomy n t with q|q|q
  · simp only [if_pos q,Submodule.mem_bot]
    exact ⟨by rintro rfl; exact ⟨Submodule.zero_mem _,fun _ => rfl,fun _ => Submodule.zero_mem _⟩,
      fun h => h.2.1 q⟩
  · subst n; simp
  simp [q.ne',not_lt.mpr q.le]

def aboveIncl (D : Action U) (N t : ℕ) (h : B ≤ C) :
    Map (D.above t B) (D.above t C) N where
  lin _ := LinearMap.id
  send := by
    intro n x _ hx
    rw [mem_above] at hx ⊢
    exact ⟨hx.1,hx.2.1,fun e => h (hx.2.2 e)⟩
  sq _ _ := rfl

def quotientLine (D : Action U) (N t : ℕ) (B : Submodule F₂ U) (φ : U →ₗ[F₂] F₂) :
    Map (D.above t B) (trivialLine.shift t) N where
  lin n := if n = t then φ else 0
  send := by
    intro n x _ _
    rw [trivial_at]
    split
    · exact Or.inl (by assumption)
    exact Or.inr rfl
  sq := by
    intro n a x _ hx
    by_cases g : a = 0
    · subst a
      rw [(D.above t B).idSq hx]
      rfl
    change (if n+a = t then φ else 0) (D.sq n a x) =
      (if a = 0 then LinearMap.id else (0 : F₂ →ₗ[F₂] F₂)) _
    rw [if_neg g,LinearMap.zero_apply]
    split
    · rw [(mem_above.mp hx).2.1 (by omega),map_zero,map_zero]
    rfl

theorem above_short (D : Action U) (N : ℕ) (φ : U →ₗ[F₂] F₂)
    (hx : x ∈ D.part t) (hb : x ∈ B) (hp : φ x = 1) :
    Short (D.aboveIncl N t (inf_le_left (a := B) (b := LinearMap.ker φ)))
      (D.quotientLine N t B φ) := by
  refine ⟨fun _ _ h => h,?_,?_⟩
  · intro n _ y hy
    by_cases q : y = 0
    · exact ⟨0,Submodule.zero_mem _,by rw [q,map_zero]⟩
    obtain rfl := (trivial_at t n y).mp hy |>.resolve_right q
    exact ⟨x,mem_above.mpr ⟨hx,fun h => (by omega),fun _ => hb⟩,by
      simp [quotientLine,hp,(Sym.binary y).resolve_left q]⟩
  intro n _ y hy
  rw [mem_above] at hy
  simp only [quotientLine,aboveIncl,LinearMap.id_apply,exists_eq_right,mem_above,
    Submodule.mem_inf,LinearMap.mem_ker]
  by_cases q : n=t
  · simp [q] at hy ⊢
    simp [hy]
  simp [q,hy]
  exact hy.2.1

end Action

end Barratt.Steen

end

/-! Free resolutions of arbitrary finite modules supported on
the low cells. The range is uniform over all Steenrod actions
compatible with the Adem relations. -/
noncomputable section
namespace Barratt.Steen
open AS

variable {U V W : Type} [AddCommGroup U] [Module F₂ U]
  [AddCommGroup V] [Module F₂ V] [AddCommGroup W] [Module F₂ W]
variable {D : Action U} {E : Action V} {F : Action W} {x y : U}
variable {b : Book} {t d n m a i j k v w N : ℕ} {u z : List ℕ}
variable {l r f : Frame} {g : ℕ × ℕ} {u₁ u₂ : Free.Pack}

namespace Action

theorem resolve_layer (h : t ≤ 9) (z : Resolved 58 bounds (D.above t ⊥))
    (hf : (D.part t : Set U).Finite) (B : Submodule F₂ U) (le : B ≤ D.part t) :
    Resolved 58 bounds (D.above t B) := by
  suffices ∀ n : ℕ, ∀ C : Submodule F₂ U, C ≤ D.part t → (C : Set U).ncard ≤ n →
      Resolved 58 bounds (D.above t C) from this _ B le le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro C hc cn
    by_cases q : ∀ x ∈ C, x = 0
    · have a : C = ⊥ := le_bot_iff.mp (fun x hx => (Submodule.mem_bot _).mpr (q x hx))
      rw [a]; exact z
    push Not at q
    obtain ⟨x,hx,gx⟩ := q
    obtain ⟨φ,hφ⟩ := separate gx
    let B' := C ⊓ LinearMap.ker φ
    have e : (B' : Set U) ⊂ (C : Set U) := by
      refine ⟨fun _ a => a.1,fun v => ?_⟩
      have g : φ x = 0 := (v hx).2
      exact one_ne_zero (hφ.symm.trans g)
    have v := Set.ncard_lt_ncard e (hf.subset hc)
    exact Resolved.horse Cert.correct (above_short D 58 φ (hc hx) hx hφ)
      (ih _ (v.trans_le cn) B' (inf_le_left.trans hc) le_rfl) (one_cell h)

theorem congr_resolved {D' : Action U} (p : Resolved 58 bounds D)
    (part : ∀ t ≤ 58, ∀ x, x ∈ D.part t ↔ x ∈ D'.part t) (sq : D.sq = D'.sq) :
    Resolved 58 bounds D' := by
  let f : Map D D' 58 := {
    lin _ := LinearMap.id
    send := fun {t x} e hx => (part t e x).mp hx
    sq := by intro n i x _ _; simp [sq] }
  exact p.transport Cert.correct f (fun {_} e x hx => ⟨x,(part _ e x).mpr hx,rfl⟩)
    (fun _ _ h => h)

theorem resolution (D : Action U)
    (hf : ∀ t ≤ 9, (D.part t : Set U).Finite)
    (hz : ∀ t, 9 < t → t ≤ 58 → ∀ x ∈ D.part t, x = 0) :
    Resolved 58 bounds D := by
  have aux : ∀ t ≤ 10, Resolved 58 bounds (D.above t (D.part t)) := by
    suffices ∀ n t, n+t=10 → Resolved 58 bounds (D.above t (D.part t)) from
      fun t ht => this (10-t) t (by omega)
    intro n
    induction n with
    | zero =>
      intro t e
      apply Resolved.zero
      intro i hi x hx
      rw [mem_above] at hx
      rcases lt_or_ge i t with a|a
      · exact hx.2.1 a
      exact hz i (by omega) hi _ hx.1
    | succ n ih =>
      intro t e
      apply resolve_layer (by omega) _ (hf t (by omega)) _ le_rfl
      refine congr_resolved (ih (t+1) (by omega)) ?_ rfl
      intro i _ x
      rw [mem_above,mem_above,Submodule.mem_bot]
      constructor
      · rintro ⟨h,g,_⟩
        exact ⟨h,fun hi => g (by omega),fun hi => g (by omega)⟩
      · rintro ⟨h,f,g⟩
        refine ⟨h,fun hi => ?_,fun hi => by rw [← hi]; exact h⟩
        rcases lt_or_eq_of_le (by omega : i ≤ t) with a|a
        · exact f a
        exact g a
  refine congr_resolved (aux 0 (by decide)) ?_ rfl
  intro i _ x
  rw [mem_above]
  exact ⟨And.left,fun h => ⟨h,fun q => (by omega),fun q => by rw [← q]; exact h⟩⟩

end Action

end Barratt.Steen

end
