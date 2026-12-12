import Barratt.AS.Binary

section

/-! The contraction of nonaugmented cochains at a vertex. -/
namespace Barratt.AS.Bin

variable {X : Type}
def K (x : X) (a : Co X F₂) : Co X F₂
  | [] => 0
  | y::l => a (x::y::l)

def P (x : X) (a : Co X F₂) := vertex (fun _ : X => a [x])
def unit (X : Type) := vertex (fun _ : X => (1 : F₂))

variable (x : X) (a b : Co X F₂)

theorem K_nil : K x a [] = 0 := rfl
theorem P_nil : P x a [] = 0 := rfl

theorem K_add : K x (a+b) = K x a + K x b := by
  funext l; cases l <;> rfl
theorem P_add : P x (a+b) = P x a + P x b := by
  funext l; rcases l with _|⟨_,_|⟨_,_⟩⟩ <;> rfl

theorem d_P : d (P x a) = 0 := by
  funext l
  by_cases h : l.length = 2
  · obtain ⟨y,z,rfl⟩ := List.length_eq_two.mp h
    change a [x] - (a [x] - 0) = 0
    rw [sub_zero,sub_self]
  · exact (vertex_len _).d _ h

theorem P_d (ha : a [] = 0) : P x (d a) = 0 := by
  funext l
  rcases l with _|⟨_,_|⟨_,_⟩⟩
  · rfl
  · change a [] - 0 = 0; rw [ha,sub_zero]
  · rfl

theorem P_constant : P x a = 0 ∨ P x a = unit X := by
  unfold P unit
  rcases (by decide : ∀ c : F₂, c = 0 ∨ c = 1) (a [x]) with h|h
  · left; rw [h]; funext l; rcases l with _|⟨_,_|⟨_,_⟩⟩ <;> rfl
  · right; rw [h]

theorem K_d (ha : a [] = 0) : K x (d a) = a + P x a + d (K x a) := by
  funext l
  rcases l with _|⟨y,_|⟨z,l⟩⟩
  · change (0 : F₂) = a [] + 0 + 0; rw [ha,zero_add,zero_add]
  · change a [y] - (a [x] - 0) = a [y] + a [x] + (0-0)
    grind
  · have e : front y (K x a) = front y (front x a) := rfl
    change d a (x::y::z::l) = a (y::z::l) + 0 + d (K x a) (y::z::l)
    rw [d_cons,d_cons (K x a),e,d_cons (front x a),add_zero]
    change _ = _ + (a (x::z::l) - _)
    rw [front_apply,sub_eq_add_neg,ZMod.neg_eq_self_mod_two]

theorem K_support {S : Set X} (hx : x ∈ S) (h : Van S a) : Van S (K x a) := by
  rintro (_|⟨y,l⟩) hy
  · rfl
  · exact (h.front hx) _ hy

theorem P_support {S : Set X} (hx : x ∈ S) (h : Van S a) : Van S (P x a) := by
  rintro (_|⟨_,_|⟨_,_⟩⟩) _
  · rfl
  · exact h [x] (by simp [hx])
  · rfl

end Barratt.AS.Bin

end

section

/-! A recursive filler for a bilinear operation. At each step
one shorter list suffices for the boundary term. -/
namespace Barratt.AS

variable {X : Type}

theorem d_faces {l : List X} {u v : Co X F₂}
    (h : ∀ s, s.length+1 = l.length → (∀ x ∈ s, x ∈ l) → u s = v s) :
    d u l = d v l := by
  induction l generalizing u v with
  | nil => rfl
  | cons x l ih =>
    rw [d_cons,d_cons,h l rfl (fun _ hx => List.mem_cons_of_mem _ hx)]
    congr 1
    apply ih
    intro s he hs
    apply h
    · simp [he]
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hs _ hy)

namespace Bin

variable {S : Set X} {F : Bin X}

def diff (F : Bin X) : Bin X := fun u v => d (F u v)

def step (F : Bin X) (a b : Co X F₂) : Co X F₂
  | [] => 0
  | x::l => F (K x a) b (x::l) + F (P x a) (K x b) (x::l)

def stage (F : Bin X) : ℕ → Bin X
  | 0 => 0
  | n+1 => step (F + diff (stage F n))

def fill (F : Bin X) : Bin X := fun a b l => stage F l.length a b l

theorem Good.diff (h : Good F) : Good (Bin.diff F) := by
  constructor
  · intro a b c; exact (congrArg d (h.left a b c)).trans (d_add _ _)
  · intro a b c; exact (congrArg d (h.right a b c)).trans (d_add _ _)
  · intros; rfl

theorem Good.step (h : Good F) : Good (Bin.step F) := by
  constructor
  · intro a b c; funext l
    cases l with
    | nil => rfl
    | cons x l => simp only [Bin.step,K_add,P_add,h.left,Pi.add_apply]; abel
  · intro a b c; funext l
    cases l with
    | nil => rfl
    | cons x l => simp only [Bin.step,K_add,h.right,Pi.add_apply]; abel
  · intros; rfl

theorem Good.stage (h : Good F) (n : ℕ) : Good (Bin.stage F n) := by
  induction n with
  | zero => exact Good.zero
  | succ n ih => exact (h.add ih.diff).step

theorem Good.fill (h : Good F) : Good (Bin.fill F) where
  left a b c := funext fun l => congrFun ((h.stage l.length).left a b c) l
  right a b c := funext fun l => congrFun ((h.stage l.length).right a b c) l
  nil _ _ := rfl

theorem Local.diff (h : Local F) : Local (Bin.diff F) := fun e => (h e).d

theorem Local.step (h : Local F) : Local (Bin.step F) := by
  intro S a b he l hl
  cases l with
  | nil => rfl
  | cons x l =>
    have hx := hl x List.mem_cons_self
    rw [Bin.step,h (he.imp (K_support x a hx) id) _ hl,
      h (he.imp (P_support x a hx) (K_support x b hx)) _ hl,zero_add]

theorem Local.stage (h : Local F) (n : ℕ) : Local (Bin.stage F n) := by
  induction n with
  | zero => exact fun _ => Van.zero _
  | succ n ih => exact Local.step (F := F + Bin.diff (Bin.stage F n)) (Local.add h (Local.diff ih))

theorem Local.fill (h : Local F) : Local (Bin.fill F) :=
  fun e l hl => h.stage l.length e l hl

theorem Silent.stage (h : Silent S F) (n : ℕ) : Silent S (Bin.stage F n) := by
  induction n with
  | zero => exact fun _ _ => Van.zero _
  | succ n ih =>
    have he : Silent S (F + diff (Bin.stage F n)) := h.add (fun a b => (ih a b).d)
    intro a b l hl
    cases l with
    | nil => rfl
    | cons x l => rw [Bin.stage,Bin.step,he _ _ _ hl,he _ _ _ hl,zero_add]

theorem Silent.fill (h : Silent S F) : Silent S (Bin.fill F) :=
  fun a b l hl => h.stage l.length a b l hl

theorem stable (F : Bin X) (n : ℕ) (u v : Co X F₂) (l : List X) (h : l.length ≤ n) :
    stage F n u v l = fill F u v l := by
  induction n generalizing u v l with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)]; rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons x l =>
      have he (a b : Co X F₂) :
          d (stage F n a b) (x::l) = d (stage F l.length a b) (x::l) := by
        apply d_faces
        intro s hs _
        have hs' : s.length = l.length := Nat.succ.inj hs
        rw [ih _ _ _ (by simp only [List.length_cons] at h; omega),fill,hs']
      simp only [fill,List.length_cons,stage,step,Pi.add_apply,diff,he]

theorem fill_eq (F : Bin X) : fill F = step (F + diff (fill F)) := by
  funext a b l
  cases l with
  | nil => rfl
  | cons x l =>
    have he (u v : Co X F₂) :
        d (stage F l.length u v) (x::l) = d (fill F u v) (x::l) := by
      apply d_faces
      intro s hs _
      exact stable _ _ _ _ _ (by simp only [List.length_cons] at hs; omega)
    rw [fill,List.length_cons,stage,step,step]
    simp only [Pi.add_apply,diff,he]

end Bin
end Barratt.AS

end

section

/-! A local acyclic-model argument. An operation commuting with
the differential and zero on the two constant vertices is the
differential of the explicitly constructed filler. -/
namespace Barratt.AS.Bin

variable {X : Type} {S : Set X} {F : Bin X}

def defect (F : Bin X) := delta (fill F) + F
def rest (F : Bin X) := F + diff (fill F)

theorem Good.rest (h : Good F) : Good (Bin.rest F) := h.add h.fill.diff

theorem K_unit (x : X) : K x (unit X) = 0 := by
  funext l; cases l <;> rfl

theorem fill_constant (h : Good F) : fill F (unit X) (unit X) = 0 := by
  funext l
  cases l with
  | nil => rfl
  | cons x l =>
    rw [fill_eq]
    change step (rest F) _ _ _ = _
    rw [step,K_unit,h.rest.left_zero,h.rest.right_zero,Pi.zero_apply,zero_add]

theorem rest_constant (h : Good F) (hr : Van S (F (unit X) (unit X)))
    (x : X) (a b : Co X F₂) : Van S (rest F (P x a) (P x b)) := by
  rcases P_constant x a with e|e
  · rw [e,h.rest.left_zero]; exact Van.zero _
  rcases P_constant x b with k|k
  · rw [k,h.rest.right_zero]; exact Van.zero _
  rw [e,k,rest,Pi.add_apply,Pi.add_apply,diff,fill_constant h,d_zero,add_zero]
  exact hr

theorem compensate (F : Bin X) (a b : Co X F₂) :
    rest F (d a) b + rest F a (d b) = delta F a b + d (defect F a b) := by
  simp only [rest,defect,delta,diff,Pi.add_apply,d_add,d_d]
  funext l; simp only [Pi.add_apply,Pi.zero_apply]; grind

theorem advance (h : Good F) (x : X) (l : List X) (a b : Co X F₂)
    (ha : a [] = 0) (hb : b [] = 0) :
    defect F a b (x::l) = rest F (P x a) (P x b) (x::l) +
      (delta F (K x a) b + d (defect F (K x a) b)) (x::l) +
      (delta F (P x a) (K x b) + d (defect F (P x a) (K x b))) (x::l) := by
  rw [← compensate,← compensate,d_P,h.rest.left_zero,zero_add]
  have e (u v : Co X F₂) : fill F u v (x::l) =
      rest F (K x u) v (x::l) + rest F (P x u) (K x v) (x::l) := by
    rw [fill_eq]; rfl
  have t : defect F a b = rest F a b + (fill F (d a) b + fill F a (d b)) := by
    simp only [defect,rest,delta,diff,Pi.add_apply]; abel
  rw [t]
  simp only [Pi.add_apply,e,P_d _ _ ha,K_d _ _ ha,K_d _ _ hb,h.rest.left_zero,
    h.rest.left,h.rest.right,Pi.zero_apply]
  grind

theorem solves (h : Good F) (hr : Van S (F (unit X) (unit X))) (hc : VanOp S (delta F)) :
    VanOp S (defect F) := by
  intro a b ha hb l
  induction l using (measure (List.length (α := X))).wf.induction generalizing a b with
  | h l ih =>
    intro hl
    cases l with
    | nil =>
      exact (h.fill.delta.add h).nil _ _
    | cons x l =>
      have he (u v : Co X F₂) (hu : u [] = 0) (hv : v [] = 0) :
          (delta F u v + d (defect F u v)) (x::l) = 0 := by
        have hd : d (defect F u v) (x::l) = d (0 : Co X F₂) (x::l) := by
          apply d_faces
          intro s hs hp
          exact ih s (show s.length < (x::l).length by omega) _ _ hu hv (fun y hy => hl _ (hp y hy))
        rw [Pi.add_apply,hd,d_zero,hc u v hu hv _ hl,zero_add]; rfl
      rw [advance h x l a b ha hb,rest_constant h hr x a b _ hl,
        he _ _ (K_nil _ _) hb,he _ _ (P_nil _ _) (K_nil _ _),zero_add,zero_add]

end Barratt.AS.Bin

end

section

/-! Equivariant homotopy of two sequences of bilinear operations.
The diagonal kills the symmetrized correction from one step earlier. -/
namespace Barratt.AS.Bin

variable {X : Type} {S : Set X} {F G : Bin X} {A : ℕ → Bin X}

theorem sym_add (F G : Bin X) : sym (F+G) = sym F + sym G := by
  funext u v; simp only [sym,swap,Pi.add_apply]; abel

theorem sym_self (F : Bin X) (a : Co X F₂) : sym F a a = 0 := twice_zero _

theorem VanOp.add_cancel (h : VanOp S (F+G)) (k : VanOp S G) : VanOp S F := by
  intro a b ha hb
  have he := (h a b ha hb).add (k a b ha hb)
  simpa only [Pi.add_apply,add_assoc,twice_zero,add_zero] using he

def correct (A : ℕ → Bin X) : ℕ → Bin X
  | 0 => A 0
  | i+1 => A (i+1) + sym (fill (correct A i))

structure System (A : ℕ → Bin X) : Prop where
  good : ∀ i, Good (A i)
  loc : ∀ i, Local (A i)

structure Valid (S : Set X) (A : ℕ → Bin X) : Prop where
  unitZero : ∀ i, Van S (A i (unit X) (unit X))
  low : VanOp S (delta (A 0))
  next : ∀ i, VanOp S (delta (A (i+1)) + sym (A i))

theorem System.correct_good (h : System A) (i : ℕ) : Good (correct A i) := by
  induction i with
  | zero => exact h.good 0
  | succ i ih => exact (h.good _).add ih.fill.sym

theorem System.correct_local (h : System A) (i : ℕ) : Local (correct A i) := by
  induction i with
  | zero => exact h.loc 0
  | succ i ih =>
    rw [correct]
    exact Local.add (F := A (i+1)) (G := sym (fill (correct A i))) (h.loc _)
      (Local.sym (F := fill (correct A i)) (Local.fill (F := correct A i) ih))

theorem correct_silent (h : ∀ i, Silent S (A i)) (i : ℕ) : Silent S (correct A i) := by
  induction i with
  | zero => exact h 0
  | succ i ih => exact (h _).add ih.fill.sym

theorem correct_self (A : ℕ → Bin X) (i : ℕ) (u : Co X F₂) :
    correct A i u u = A i u u := by
  cases i with
  | zero => rfl
  | succ i => rw [correct,Pi.add_apply,Pi.add_apply,sym_self,add_zero]

theorem sym_correct (A : ℕ → Bin X) (i : ℕ) : sym (correct A i) = sym (A i) := by
  cases i with
  | zero => rfl
  | succ i => rw [correct,sym_add,sym_sym,add_zero]

theorem Valid.solved (h : Valid S A) (g : System A) (i : ℕ) :
    VanOp S (defect (correct A i)) := by
  induction i with
  | zero => exact solves (g.good 0) (h.unitZero 0) h.low
  | succ i ih =>
    apply solves (g.correct_good _)
    · rw [correct_self]; exact h.unitZero _
    have e := (h.next i).add ih.sym
    rw [defect,sym_add,sym_correct] at e
    have t : ∀ f g z : Bin X, f + g + (z + g) = f + z := by
      intro f g z
      funext a b
      simp only [Pi.add_apply,add_add_add_comm (f a b) (g a b) (z a b),twice_zero,add_zero]
    rw [t] at e
    rw [correct,delta_add,delta_sym]
    exact e

theorem Valid.diagonal (h : Valid S A) (g : System A) (i : ℕ) (u : Co X F₂)
    (hu : u [] = 0) (hc : Van S (d u)) :
    Van S (A i u u - d (fill (correct A i) u u)) := by
  have e := h.solved g i u u hu hu
  have l : Local (fill (correct A i)) :=
    Local.fill (F := correct A i) (g.correct_local i)
  have f := (e.sub (l (Or.inl hc) (b := u))).sub (l (Or.inr hc) (a := u))
  simp only [defect,Pi.add_apply,delta,correct_self] at f
  convert f using 1
  funext t; simp only [Pi.add_apply,Pi.sub_apply]; grind

end Barratt.AS.Bin

end
