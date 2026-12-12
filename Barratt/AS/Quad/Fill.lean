import Barratt.AS.Iterate

section

/-! Quadrilinear operations and the two commuting symmetries of
the square. The differential is taken on normalized inputs. -/
namespace Barratt.AS
abbrev Quad (X : Type) := Co X F₂ → Co X F₂ → Co X F₂ → Co X F₂ → Co X F₂

namespace Quad
variable {X : Type} {F G H : Quad X}

def diff (F : Quad X) : Quad X := fun a b c e => d (F a b c e)

def delta (F : Quad X) : Quad X := fun a b c e =>
  d (F a b c e) + F (d a) b c e + F a (d b) c e + F a b (d c) e + F a b c (d e)

def row (F : Quad X) : Quad X := fun a b c e => F c e a b
def col (F : Quad X) : Quad X := fun a b c e => F b a e c
def diag (F : Quad X) : Quad X := fun a b c e => F a c b e
def R (F : Quad X) := F + row F
def C (F : Quad X) := F + col F

structure Good (F : Quad X) : Prop where
  a₁ : ∀ a b c e t, F (a+t) b c e = F a b c e + F t b c e
  a₂ : ∀ a b c e t, F a (b+t) c e = F a b c e + F a t c e
  a₃ : ∀ a b c e t, F a b (c+t) e = F a b c e + F a b t e
  a₄ : ∀ a b c e t, F a b c (e+t) = F a b c e + F a b c t
  nil : ∀ a b c e, F a b c e [] = 0
  loc : ∀ {S : Set X} {a b c e}, Van S a ∨ Van S b ∨ Van S c ∨ Van S e → Van S (F a b c e)

def Same (F G : Quad X) := ∀ a b c e, a [] = 0 → b [] = 0 → c [] = 0 → e [] = 0 →
    F a b c e = G a b c e

theorem Same.refl (F : Quad X) : Same F F := fun _ _ _ _ _ _ _ _ => rfl
theorem Same.symm (h : Same F G) : Same G F :=
  fun _ _ _ _ a b c e => (h _ _ _ _ a b c e).symm
theorem Same.trans (h : Same F G) (k : Same G H) : Same F H :=
  fun _ _ _ _ a b c e => (h _ _ _ _ a b c e).trans (k _ _ _ _ a b c e)
theorem Same.add {K : Quad X} (h : Same F G) (k : Same H K) : Same (F+H) (G+K) :=
  fun _ _ _ _ a b c e => congrArg₂ (· + ·) (h _ _ _ _ a b c e) (k _ _ _ _ a b c e)

theorem Good.zero : Good (0 : Quad X) := by
  constructor
  · intros; exact (zero_add _).symm
  · intros; exact (zero_add _).symm
  · intros; exact (zero_add _).symm
  · intros; exact (zero_add _).symm
  · intros; rfl
  · intros; exact Van.zero _

theorem Good.z₁ (h : Good F) (b c e) : F 0 b c e = 0 := by
  have t := h.a₁ 0 b c e 0; rwa [zero_add,twice_zero] at t
theorem Good.z₂ (h : Good F) (a c e) : F a 0 c e = 0 := by
  have t := h.a₂ a 0 c e 0; rwa [zero_add,twice_zero] at t
theorem Good.z₃ (h : Good F) (a b e) : F a b 0 e = 0 := by
  have t := h.a₃ a b 0 e 0; rwa [zero_add,twice_zero] at t
theorem Good.z₄ (h : Good F) (a b c) : F a b c 0 = 0 := by
  have t := h.a₄ a b c 0 0; rwa [zero_add,twice_zero] at t

theorem Good.add (h : Good F) (k : Good G) : Good (F+G) := by
  constructor
  · intros; simp only [Pi.add_apply,h.a₁,k.a₁]; abel
  · intros; simp only [Pi.add_apply,h.a₂,k.a₂]; abel
  · intros; simp only [Pi.add_apply,h.a₃,k.a₃]; abel
  · intros; simp only [Pi.add_apply,h.a₄,k.a₄]; abel
  · intros; simp only [Pi.add_apply,h.nil,k.nil,add_zero]
  · exact fun e => (h.loc e).add (k.loc e)

theorem Good.diff (h : Good F) : Good (Quad.diff F) := by
  constructor
  · intros; rw [Quad.diff,h.a₁,d_add]; rfl
  · intros; rw [Quad.diff,h.a₂,d_add]; rfl
  · intros; rw [Quad.diff,h.a₃,d_add]; rfl
  · intros; rw [Quad.diff,h.a₄,d_add]; rfl
  · intros; rfl
  · exact fun e => (h.loc e).d

theorem Good.row (h : Good F) : Good (Quad.row F) :=
  ⟨fun _ _ _ _ _ => h.a₃ _ _ _ _ _,fun _ _ _ _ _ => h.a₄ _ _ _ _ _,
   fun _ _ _ _ _ => h.a₁ _ _ _ _ _,fun _ _ _ _ _ => h.a₂ _ _ _ _ _,
   fun _ _ _ _ => h.nil _ _ _ _,fun e => h.loc (by tauto)⟩

theorem Good.col (h : Good F) : Good (Quad.col F) :=
  ⟨fun _ _ _ _ _ => h.a₂ _ _ _ _ _,fun _ _ _ _ _ => h.a₁ _ _ _ _ _,
   fun _ _ _ _ _ => h.a₄ _ _ _ _ _,fun _ _ _ _ _ => h.a₃ _ _ _ _ _,
   fun _ _ _ _ => h.nil _ _ _ _,fun e => h.loc (by tauto)⟩

theorem Good.diag (h : Good F) : Good (Quad.diag F) :=
  ⟨fun _ _ _ _ _ => h.a₁ _ _ _ _ _,fun _ _ _ _ _ => h.a₃ _ _ _ _ _,
   fun _ _ _ _ _ => h.a₂ _ _ _ _ _,fun _ _ _ _ _ => h.a₄ _ _ _ _ _,
   fun _ _ _ _ => h.nil _ _ _ _,fun e => h.loc (by tauto)⟩

theorem Good.R (h : Good F) : Good (Quad.R F) := h.add h.row
theorem Good.C (h : Good F) : Good (Quad.C F) := h.add h.col

theorem Good.sum {ι : Type} (s : Finset ι) (f : ι → Quad X) (h : ∀ i, Good (f i)) :
    Good (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Good.zero
  | @insert a s ha ih => rw [Finset.sum_insert ha]; exact (h a).add ih

end Quad
end Barratt.AS

end

section

/-! The two commuting reflections of a square and transposition
of the matrix of inputs. -/
namespace Barratt.AS.Quad
variable {X : Type} {F G : Quad X}

theorem twice (F : Quad X) : F + F = 0 := by
  funext a b c e; exact twice_zero _

theorem Same.R (h : Same F G) : Same (Quad.R F) (Quad.R G) :=
  h.add (fun _ _ _ _ a b c e => h _ _ _ _ c e a b)

theorem Same.C (h : Same F G) : Same (Quad.C F) (Quad.C G) :=
  h.add (fun _ _ _ _ a b c e => h _ _ _ _ b a e c)

theorem Same.diag (h : Same F G) : Same (Quad.diag F) (Quad.diag G) :=
  fun _ _ _ _ a b c e => h _ _ _ _ a c b e

theorem delta_add (F G : Quad X) : delta (F+G) = delta F + delta G := by
  funext a b c e; simp only [delta,Pi.add_apply,d_add]; abel

theorem R_add (F G : Quad X) : R (F+G) = R F + R G := by
  funext a b c e; simp only [R,row,Pi.add_apply]; abel

theorem C_add (F G : Quad X) : C (F+G) = C F + C G := by
  funext a b c e; simp only [C,col,Pi.add_apply]; abel

theorem diag_add (F G : Quad X) : diag (F+G) = diag F + diag G := rfl
theorem diag_R (F : Quad X) : diag (R F) = C (diag F) := rfl
theorem diag_C (F : Quad X) : diag (C F) = R (diag F) := rfl

theorem delta_R (F : Quad X) : delta (R F) = R (delta F) := by
  rw [R,delta_add]
  funext a b c e; simp only [R,row,Pi.add_apply,delta]; abel

theorem delta_C (F : Quad X) : delta (C F) = C (delta F) := by
  rw [C,delta_add]
  funext a b c e; simp only [C,col,Pi.add_apply,delta]; abel

theorem delta_diag (F : Quad X) : delta (diag F) = diag (delta F) := by
  funext a b c e; simp only [diag,delta]; abel

theorem R_C (F : Quad X) : R (C F) = C (R F) := by
  funext a b c e; simp only [C,col,R,row,Pi.add_apply]; abel

theorem R_self (F : Quad X) : R (R F) = 0 := by
  funext a b c e
  change F a b c e + F c e a b + (F c e a b + F a b c e) = 0
  rw [add_comm (F c e a b),twice_zero]

theorem C_self (F : Quad X) : C (C F) = 0 := by
  funext a b c e
  change F a b c e + F b a e c + (F b a e c + F a b c e) = 0
  rw [add_comm (F b a e c),twice_zero]

theorem R_zero : R (0 : Quad X) = 0 := zero_add _
theorem C_zero : C (0 : Quad X) = 0 := zero_add _
theorem delta_zero : delta (0 : Quad X) = 0 := by
  funext a b c e
  simp [delta]

theorem R_diag (F : Quad X) (u : Co X F₂) : R F u u u u = 0 := twice_zero _
theorem C_diag (F : Quad X) (u : Co X F₂) : C F u u u u = 0 := twice_zero _

theorem add_cancel (F G H : Quad X) : F + G + (H + G) = F + H := by
  rw [add_add_add_comm,twice,add_zero]

end Barratt.AS.Quad

end

section

/-! A contraction for the tensor of four augmented cochain complexes. -/
namespace Barratt.AS
namespace Quad
open Bin (K P K_add P_add K_support P_support)

variable {X : Type} {F : Quad X}

def step (F : Quad X) (a b c e : Co X F₂) : Co X F₂
  | [] => 0
  | x::l => F (K x a) b c e (x::l) + F (P x a) (K x b) c e (x::l) +
      F (P x a) (P x b) (K x c) e (x::l) + F (P x a) (P x b) (P x c) (K x e) (x::l)

def stage (F : Quad X) : ℕ → Quad X
  | 0 => 0
  | n+1 => step (F + diff (stage F n))

def fill (F : Quad X) : Quad X := fun a b c e l => stage F l.length a b c e l

theorem Good.step (h : Good F) : Good (Quad.step F) := by
  constructor
  · intro a b c e t; funext l
    cases l with
    | nil => rfl
    | cons x l => simp only [Quad.step,K_add,P_add,h.a₁,Pi.add_apply]; abel
  · intro a b c e t; funext l
    cases l with
    | nil => rfl
    | cons x l => simp only [Quad.step,K_add,P_add,h.a₂,Pi.add_apply]; abel
  · intro a b c e t; funext l
    cases l with
    | nil => rfl
    | cons x l => simp only [Quad.step,K_add,P_add,h.a₃,Pi.add_apply]; abel
  · intro a b c e t; funext l
    cases l with
    | nil => rfl
    | cons x l => simp only [Quad.step,K_add,h.a₄,Pi.add_apply]; abel
  · intros; rfl
  · intro S a b c e he l hl
    cases l with
    | nil => rfl
    | cons x l =>
      have hx := hl x List.mem_cons_self
      rw [Quad.step]
      have hp (u : Co X F₂) : Van S u → Van S (P x u) := P_support x u hx
      have hk (u : Co X F₂) : Van S u → Van S (K x u) := K_support x u hx
      rw [h.loc (he.imp (hk a) id) _ hl,
        h.loc (he.imp (hp a) (fun v => v.imp (hk b) id)) _ hl,
        h.loc (he.imp (hp a) (fun v => v.imp (hp b) (fun w => w.imp (hk c) id))) _ hl,
        h.loc (he.imp (hp a) (fun v => v.imp (hp b) (fun w => w.imp (hp c) (hk e)))) _ hl,
        zero_add,zero_add,zero_add]

theorem Good.stage (h : Good F) (n : ℕ) : Good (Quad.stage F n) := by
  induction n with
  | zero => exact Good.zero
  | succ n ih => exact (h.add ih.diff).step

theorem Good.fill (h : Good F) : Good (Quad.fill F) where
  a₁ a b c e t := funext fun l => congrFun ((h.stage l.length).a₁ a b c e t) l
  a₂ a b c e t := funext fun l => congrFun ((h.stage l.length).a₂ a b c e t) l
  a₃ a b c e t := funext fun l => congrFun ((h.stage l.length).a₃ a b c e t) l
  a₄ a b c e t := funext fun l => congrFun ((h.stage l.length).a₄ a b c e t) l
  nil _ _ _ _ := rfl
  loc e l hl := (h.stage l.length).loc e l hl

theorem stable (F : Quad X) (n : ℕ) (u v w z : Co X F₂) (l : List X) (h : l.length ≤ n) :
    stage F n u v w z l = fill F u v w z l := by
  induction n generalizing u v w z l with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)]; rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons x l =>
      have he (a b c e : Co X F₂) :
          d (stage F n a b c e) (x::l) = d (stage F l.length a b c e) (x::l) := by
        apply d_faces
        intro s hs _
        have hs' : s.length = l.length := Nat.succ.inj hs
        rw [ih _ _ _ _ _ (by simp only [List.length_cons] at h; omega),fill,hs']
      simp only [fill,List.length_cons,stage,step,Pi.add_apply,diff,he]

theorem fill_eq (F : Quad X) : fill F = step (F + diff (fill F)) := by
  funext a b c e l
  cases l with
  | nil => rfl
  | cons x l =>
    have he (u v w z : Co X F₂) :
        d (stage F l.length u v w z) (x::l) = d (fill F u v w z) (x::l) := by
      apply d_faces
      intro s hs _
      exact stable _ _ _ _ _ _ _ (by simp only [List.length_cons] at hs; omega)
    rw [fill,List.length_cons,stage,step,step]
    simp only [Pi.add_apply,diff,he]

end Quad
end Barratt.AS

end

section

/-! The contraction solves a quadrilinear coboundary problem. -/
namespace Barratt.AS.Quad
open Bin (K P unit K_nil P_nil K_unit P_d K_d d_P P_constant)

variable {X : Type} {F : Quad X}

def defect (F : Quad X) := delta (fill F) + F
def rest (F : Quad X) := F + diff (fill F)

theorem Good.rest (h : Good F) : Good (Quad.rest F) := h.add h.fill.diff

theorem fill_constant (h : Good F) : fill F (unit X) (unit X) (unit X) (unit X) = 0 := by
  funext l
  cases l with
  | nil => rfl
  | cons x l =>
    rw [fill_eq]
    change step (rest F) _ _ _ _ _ = _
    simp only [step,K_unit,h.rest.z₁,h.rest.z₂,h.rest.z₃,h.rest.z₄,Pi.zero_apply,zero_add]

theorem rest_constant (h : Good F) (hr : F (unit X) (unit X) (unit X) (unit X) = 0)
    (x : X) (a b c e : Co X F₂) : rest F (P x a) (P x b) (P x c) (P x e) = 0 := by
  rcases P_constant x a with h₁|h₁
  · rw [h₁,h.rest.z₁]
  rcases P_constant x b with h₂|h₂
  · rw [h₂,h.rest.z₂]
  rcases P_constant x c with h₃|h₃
  · rw [h₃,h.rest.z₃]
  rcases P_constant x e with h₄|h₄
  · rw [h₄,h.rest.z₄]
  simp only [h₁,h₂,h₃,h₄,rest,Pi.add_apply,hr,diff,fill_constant h,d_zero,add_zero]

theorem compensate (F : Quad X) (a b c e : Co X F₂) :
    rest F (d a) b c e + rest F a (d b) c e + rest F a b (d c) e + rest F a b c (d e) =
      delta F a b c e + d (defect F a b c e) := by
  simp only [rest,defect,delta,diff,Pi.add_apply,d_add,d_d]
  funext l; simp only [Pi.add_apply,Pi.zero_apply]; grind

set_option maxHeartbeats 800000 in
theorem advance (h : Good F) (x : X) (l : List X) (a b c e : Co X F₂)
    (ha : a [] = 0) (hb : b [] = 0) (hc : c [] = 0) (he : e [] = 0) :
    defect F a b c e (x::l) = rest F (P x a) (P x b) (P x c) (P x e) (x::l) +
      (delta F (K x a) b c e + d (defect F (K x a) b c e)) (x::l) +
      (delta F (P x a) (K x b) c e + d (defect F (P x a) (K x b) c e)) (x::l) +
      (delta F (P x a) (P x b) (K x c) e + d (defect F (P x a) (P x b) (K x c) e)) (x::l) +
      (delta F (P x a) (P x b) (P x c) (K x e) +
        d (defect F (P x a) (P x b) (P x c) (K x e))) (x::l) := by
  rw [← compensate,← compensate,← compensate,← compensate]
  have z (u v w y : Co X F₂) : fill F u v w y (x::l) =
      rest F (K x u) v w y (x::l) + rest F (P x u) (K x v) w y (x::l) +
      rest F (P x u) (P x v) (K x w) y (x::l) +
      rest F (P x u) (P x v) (P x w) (K x y) (x::l) := by rw [fill_eq]; rfl
  have t : defect F a b c e = rest F a b c e +
      (fill F (d a) b c e + fill F a (d b) c e + fill F a b (d c) e + fill F a b c (d e)) := by
    simp only [defect,rest,delta,diff,Pi.add_apply]; abel
  rw [t]
  simp only [Pi.add_apply,z,P_d _ _ ha,P_d _ _ hb,P_d _ _ hc,K_d _ _ ha,K_d _ _ hb,
    K_d _ _ hc,K_d _ _ he,d_P,h.rest.z₁,h.rest.z₂,h.rest.z₃,h.rest.a₁,h.rest.a₂,
    h.rest.a₃,h.rest.a₄,Pi.zero_apply]
  clear z t; grind

theorem solves (h : Good F) (hr : F (unit X) (unit X) (unit X) (unit X) = 0)
    (hz : Same (delta F) 0) : Same (defect F) 0 := by
  intro a b c e ha hb hc he
  funext l
  induction l using (measure (List.length (α := X))).wf.induction generalizing a b c e with
  | h l ih =>
    cases l with
    | nil =>
      simp only [defect,delta,Pi.add_apply,d_nil,h.nil,h.fill.nil,zero_add]; rfl
    | cons x l =>
      have k (a b c e : Co X F₂) (hu : a [] = 0) (hv : b [] = 0)
          (hw : c [] = 0) (hx : e [] = 0) :
          (delta F a b c e + d (defect F a b c e)) (x::l) = 0 := by
        have hd : d (defect F a b c e) (x::l) = d (0 : Co X F₂) (x::l) := by
          apply d_faces
          intro s hs _
          exact ih s (show s.length < (x::l).length by omega) _ _ _ _ hu hv hw hx
        rw [Pi.add_apply,hd,d_zero,hz _ _ _ _ hu hv hw hx]; exact zero_add _
      rw [advance h x l a b c e ha hb hc he,rest_constant h hr x a b c e,
        k _ _ _ _ (K_nil _ _) hb hc he,k _ _ _ _ (P_nil _ _) (K_nil _ _) hc he,
        k _ _ _ _ (P_nil _ _) (P_nil _ _) (K_nil _ _) he,
        k _ _ _ _ (P_nil _ _) (P_nil _ _) (P_nil _ _) (K_nil _ _)]
      simp only [Pi.zero_apply,zero_add]

end Barratt.AS.Quad

end
