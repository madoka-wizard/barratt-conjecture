import Barratt.Steenrod.Family

/-! Splitting and joining consecutive blocks of coordinates. -/
noncomputable section
namespace Barratt.Steen
open AS

variable {U V W : Type} [AddCommGroup U] [Module F₂ U]
  [AddCommGroup V] [Module F₂ V] [AddCommGroup W] [Module F₂ W]
variable {D : Action U} {E : Action V} {F : Action W} {x y : U}
variable {b : Book} {t d n m a i j k v w N : ℕ} {u z : List ℕ}

def merge (n v w : ℕ) := v ^^^ (w <<< n)

theorem low_merge (h : v < 2 ^ n) (w : ℕ) : merge n v w % 2^n = v := by
  rw [merge,Nat.xor_mod_two_pow,Nat.mod_eq_of_lt h,Nat.shiftLeft_eq,Nat.mul_mod_left,Nat.xor_zero]

theorem high_merge (h : v < 2 ^ n) (w : ℕ) : merge n v w >>> n = w := by
  rw [merge,Nat.shiftRight_xor_distrib,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt h,
    Nat.zero_xor,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel _ (by positivity)]

theorem merge_split (n v : ℕ) : merge n (v % 2^n) (v >>> n) = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [merge,Nat.testBit_xor,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases e : i < n
  · simp [e,not_le.mpr e]
  simp [e,le_of_not_gt e,Nat.add_sub_of_le (le_of_not_gt e)]

theorem merge_lt (h : v < 2^n) (g : w < 2^m) : merge n v w < 2^(n+m) := by
  apply Nat.xor_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [Nat.shiftLeft_eq,add_comm n m,pow_add]
  exact Nat.mul_lt_mul_of_pos_right g (by positivity)

theorem apply_short (k : ℕ) {f : ℕ → ℕ} (h : ∀ j, 2^j ≤ v → f (i+j) < 2^n) :
    applyBits k i v f < 2^n := by
  induction k generalizing i v with
  | zero =>
    rw [applyBits]
    split
    · positivity
    simpa using h 0 (by rw [pow_zero]; omega)
  | succ k ih =>
    rw [applyBits]
    split
    · positivity
    apply Nat.xor_lt_two_pow
    · exact ih (fun j hj => h j (hj.trans (Nat.mod_le ..)))
    apply ih
    intro j hj
    rw [add_assoc]
    apply h
    rw [Nat.shiftRight_eq_div_pow,Nat.le_div_iff_mul_le (by positivity)] at hj
    rwa [pow_add,mul_comm]

theorem Action.short (h : D.Col b n x d a) (hv : v < 2^b.dim d) :
    b.action d a v < 2^b.dim (d+a) := by
  apply apply_short
  intro j hj
  rw [zero_add]
  exact (h j (by
    by_contra g
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt g)
    omega)).1

end Barratt.Steen

end

/-! The packed coordinates form a bijection in each checked degree. -/
noncomputable section
namespace Barratt.Steen
open AS

namespace Free
open Space
variable {l f r : Frame} {g : ℕ × ℕ} {u z : Pack}
variable {b : Book} {t d n m a i j k v w N : ℕ}

def block (b : Book) (t g v : ℕ) : A := if g ≤ t then code b 64 (t-g) v else 0
def emit (b : Book) (t : ℕ) : Frame → ℕ → Pack
  | [], _ => 0
  | g::l, v => join (block b t g.1 (v % 2^(width b t g.1))) (emit b t l (v >>> width b t g.1))

theorem block_binary (b : Book) (t g : ℕ) : Binary (block b t g) := by
  by_cases h : g ≤ t
  · unfold Binary block
    simp only [if_pos h]
    exact code_binary b 64 (t-g)
  simp [Binary,block,h]

theorem emit_binary (b : Book) (t : ℕ) (l : Frame) : Binary (emit b t l) := by
  induction l with
  | nil => simp [Binary,emit]
  | cons g l ih =>
    constructor
    · rw [emit,Nat.zero_mod,Nat.zero_shiftRight,(block_binary ..).1,ih.1]
      exact eq rfl rfl
    · intro v w
      rw [emit,emit,emit,Nat.xor_mod_two_pow,Nat.shiftRight_xor_distrib,
        (block_binary ..).2,ih.2]
      exact eq rfl rfl

theorem emit_part (h : Good b N) (e : t ≤ N) (l : Frame) (v : ℕ) :
    emit b t l v ∈ (system l).part t := by
  induction l generalizing v with
  | nil => rw [emit]; exact Submodule.zero_mem _
  | cons g l ih =>
    rw [emit,mem_cons,head_join,drop_join]
    refine ⟨?_,ih _⟩
    by_cases q : g.1 ≤ t
    · simp only [block,Action.shift,if_pos q]
      exact code_part h (by omega) _ _
    rw [block,if_neg q]; exact Submodule.zero_mem _

theorem emit_zero (h : Good b N) (e : t ≤ N) (p : v < 2 ^ size b t l)
    (q : emit b t l v = 0) : v = 0 := by
  have := h.bound
  induction l generalizing v with
  | nil => simpa [size] using p
  | cons g l ih =>
    rw [size] at p
    rw [emit] at q
    have d := congrFun q 0
    rw [head_join,Pi.zero_apply] at d
    have z := ih (shr_short p) (congrArg drop q)
    have f : v % 2 ^ width b t g.1 = 0 := by
      by_cases r : g.1 ≤ t
      · rw [block,if_pos r] at d
        rw [width,if_pos r] at d ⊢
        exact code_inj h (by omega) (by omega) (Nat.mod_lt _ (by positivity)) d
      simp [width,r,Nat.mod_one]
    have w := merge_split (width b t g.1) v
    simp only [f,z,merge,Nat.zero_shiftLeft,Nat.xor_zero] at w
    exact w.symm

theorem emit_inj (h : Good b N) (e : t ≤ N) (p : v < 2 ^ size b t l)
    (q : w < 2 ^ size b t l) (d : emit b t l v = emit b t l w) : v = w := by
  have y := emit_zero h e (Nat.xor_lt_two_pow p q) (by rw [(emit_binary ..).2,d,dup])
  have r := congrArg (fun z => z ^^^ w) y
  simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] using r

theorem emit_surj (h : Good b N) (e : t ≤ N) (q : u ∈ (system l).part t) :
    ∃ v < 2 ^ size b t l, emit b t l v = u := by
  have := h.bound
  induction l generalizing u with
  | nil =>
    rw [mem_nil] at q
    exact ⟨0,by positivity,q.symm⟩
  | cons g l ih =>
    rw [mem_cons] at q
    obtain ⟨w,hw,ew⟩ := ih q.2
    have l₀ : ∃ v < 2 ^ width b t g.1, block b t g.1 v = u 0 := by
      have p := q.1
      by_cases r : g.1 ≤ t
      · simp only [block,Action.shift,width,if_pos r] at p ⊢
        exact code_surj h (by omega) (by omega) p
      simp only [Action.shift,if_neg r,Submodule.mem_bot] at p
      exact ⟨0,by positivity,by rw [block,if_neg r,p]⟩
    obtain ⟨v,hv,ev⟩ := l₀
    rw [size]
    refine ⟨_,merge_lt hv hw,?_⟩
    rw [emit,low_merge hv,high_merge hv,ev,ew]
    exact eq rfl rfl

end Free

end Barratt.Steen

end

/-! Evaluation of a square on a packed vector, including the case
where a generator first enters the range. -/
noncomputable section
namespace Barratt.Steen
open AS

namespace Free
open Space
variable {l f r : Frame} {g : ℕ × ℕ} {u z : Pack}
variable {b : Book} {t d n m a i j k v w N : ℕ}

theorem block_act (h : Good b N) (e : t+a ≤ N) (hv : v < 2 ^ width b t d) :
    b.action (t-d) a v < 2 ^ width b (t+a) d ∧
    block b (t+a) d (b.action (t-d) a v) = (line 64).sq (t-d) a (block b t d v) := by
  by_cases q : d ≤ t
  · have g := Action.columns h (show t-d+a ≤ N by omega) (gen_mem 64)
    rw [width,if_pos q] at hv
    have r := Action.apply_col g hv
    rw [zero_add] at r
    simp only [width,block,if_pos q,if_pos (show d ≤ t+a by omega),show t+a-d=t-d+a by omega]
    exact ⟨Action.short g hv,r⟩
  have z : v=0 := by simpa [width,q] using hv
  subst v
  have p : b.action (t-d) a 0 = 0 := by rw [Book.action,applyBits,if_pos rfl]
  rw [p,(block_binary ..).1,(block_binary ..).1,map_zero]
  exact ⟨by positivity,rfl⟩

theorem emit_act (h : Good b N) (e : t+a ≤ N) (l : Frame) (v : ℕ) :
    emit b (t+a) l (act b t a v l) = (system l).sq t a (emit b t l v) := by
  induction l generalizing v with
  | nil => rw [emit,emit,map_zero]
  | cons g l ih =>
    have z := block_act h e (Nat.mod_lt v (by positivity : 0 < 2 ^ width b t g.1))
    have m : act b t a v (g::l) = merge (width b (t+a) g.1)
        (b.action (t-g.1) a (v%2^width b t g.1)) (act b t a (v >>> width b t g.1) l) := rfl
    rw [m,emit,emit,high_merge z.1,low_merge z.1,z.2,ih]
    exact eq rfl rfl

theorem word_action {u : List ℕ} (h : Good b N) (e : t+d ≤ N) (l : Frame) (v : ℕ)
    (r : Place b d i u) (p : d ≤ k) :
    emit b (t+d) l (applyWord b l t v k d i) =
      (system l).run t u (emit b t l v) := by
  induction r generalizing k with
  | start =>
    cases k <;> simp [applyWord]
  | @next m j u a r q f ih =>
    have g := h.decode (show m+a ≤ N by omega) r q f
    cases k with
    | zero => omega
    | succ k =>
      have := h.bound
      simp only [applyWord,if_neg (show m+a ≠ 0 by omega),g,
        show (a+64*j)%64 = a by omega,show (a+64*j)/64 = j by omega,Nat.add_sub_cancel]
      rw [← add_assoc,emit_act h (by omega),ih (by omega) (by omega),Action.run_cons,r.total]

end Free

end Barratt.Steen

end

/-! Interpretation of a packed word vector under an arbitrary
homogeneous assignment of the generators. -/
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


def Fits (D : Action U) (l : Frame) (p : ℕ → U) : Prop :=
  ∀ i g, l[i]? = some g → p i ∈ D.part g.1

def next (p : ℕ → U) := fun i => p (i+1)

theorem fits_cons : Fits D (g::l) p ↔ p 0 ∈ D.part g.1 ∧ Fits D l (next p) := by
  constructor
  · intro h
    exact ⟨h 0 g rfl,fun i y e => h (i+1) y e⟩
  · rintro ⟨h,t⟩ (_|i) y e
    · simp at e; subst y; exact h
    exact t i y e

def partEval (D : Action U) (b : Book) (t g : ℕ) (x : U) (v : ℕ) :=
  if g ≤ t then D.read b g (t-g) x v else 0

def eval (D : Action U) (b : Book) (t : ℕ) : Frame → (ℕ → U) → ℕ → U
  | [], _, _ => 0
  | g::l, p, v => partEval D b t g.1 (p 0) (v % 2^width b t g.1) +
    eval D b t l (next p) (v >>> width b t g.1)

theorem part_binary (D : Action U) (b : Book) (t d : ℕ) (x : U) :
    Binary (partEval D b t d x) := by
  by_cases h : d ≤ t
  · unfold Binary partEval
    simp only [if_pos h]
    exact D.binary b d (t-d) x
  simp [Binary,partEval,h]

theorem eval_binary (D : Action U) (b : Book) (t : ℕ) (l : Frame) (p : ℕ → U) :
    Binary (eval D b t l p) := by
  induction l generalizing p with
  | nil => simp [Binary,eval]
  | cons g l ih =>
    constructor
    · rw [eval,Nat.zero_mod,Nat.zero_shiftRight,(part_binary ..).1,(ih _).1,zero_add]
    · intro v w
      rw [eval,eval,eval,Nat.xor_mod_two_pow,Nat.shiftRight_xor_distrib,
        (part_binary ..).2,(ih _).2]
      abel

theorem eval_part (h : Good b N) (e : t ≤ N) (hp : Fits D l p) (v : ℕ) :
    eval D b t l p v ∈ D.part t := by
  induction l generalizing p v with
  | nil => rw [eval]; exact Submodule.zero_mem _
  | cons g l ih =>
    rw [fits_cons] at hp
    rw [eval]
    refine Submodule.add_mem _ ?_ (ih hp.2 _)
    rw [partEval]
    split
    · have r := Action.read_part h (show t-g.1 ≤ N by omega) hp.1 (v%2^width b t g.1)
      rwa [Nat.add_sub_of_le (by omega)] at r
    exact Submodule.zero_mem _

theorem one_act (h : Good b N) (e : t+a ≤ N) (hx : x ∈ D.part d) (hv : v < 2 ^ width b t d) :
    partEval D b (t+a) d x (b.action (t-d) a v) = D.sq t a (partEval D b t d x v) := by
  by_cases q : d ≤ t
  · have g := Action.columns h (show t-d+a ≤ N by omega) hx
    rw [width,if_pos q] at hv
    have r := Action.apply_col g hv
    rw [Nat.add_sub_of_le q] at r
    simp only [partEval,if_pos q,if_pos (show d ≤ t+a by omega),show t+a-d=t-d+a by omega]
    exact r
  have z : v=0 := by simpa [width,q] using hv
  subst v
  have r : b.action (t-d) a 0 = 0 := by rw [Book.action,applyBits,if_pos rfl]
  rw [r,(part_binary ..).1,(part_binary ..).1,map_zero]

theorem eval_act (h : Good b N) (e : t+a ≤ N) (hp : Fits D l p) (v : ℕ) :
    eval D b (t+a) l p (act b t a v l) = D.sq t a (eval D b t l p v) := by
  induction l generalizing p v with
  | nil => rw [eval,eval,map_zero]
  | cons g l ih =>
    rw [fits_cons] at hp
    have z := block_act h e (Nat.mod_lt v (by positivity : 0 < 2 ^ width b t g.1))
    have m : act b t a v (g::l) = merge (width b (t+a) g.1)
        (b.action (t-g.1) a (v%2^width b t g.1)) (act b t a (v >>> width b t g.1) l) := rfl
    rw [m,eval,eval,high_merge z.1,low_merge z.1,one_act h e hp.1 (Nat.mod_lt _ (by positivity)),
      ih hp.2,map_add]

theorem act_lt (h : Good b N) (e : t+a ≤ N) (l : Frame) (v : ℕ) :
    act b t a v l < 2 ^ size b (t+a) l := by
  induction l generalizing v with
  | nil => rw [act]; positivity
  | cons g l ih =>
    exact merge_lt (block_act h e (Nat.mod_lt v (by positivity : 0 < 2 ^ width b t g.1))).1
      (ih (v >>> width b t g.1))

end Free

end Barratt.Steen

end

/-! Degreewise linear maps of Steenrod modules up to a finite bound. -/
noncomputable section
namespace Barratt.Steen
open AS

variable {U V W : Type} [AddCommGroup U] [Module F₂ U]
  [AddCommGroup V] [Module F₂ V] [AddCommGroup W] [Module F₂ W]
variable {D : Action U} {E : Action V} {F : Action W} {x y : U}
variable {b : Book} {t d n m a i j k v w N : ℕ} {u z : List ℕ}

structure Map (D : Action U) (E : Action V) (N : ℕ) where
  lin : ℕ → U →ₗ[F₂] V
  send : ∀ {t x}, t ≤ N → x ∈ D.part t → lin t x ∈ E.part t
  sq : ∀ {t a x}, t+a ≤ N → x ∈ D.part t →
    lin (t+a) (D.sq t a x) = E.sq t a (lin t x)

namespace Map

def «then» (f : Map D E N) (g : Map E F N) : Map D F N where
  lin t := (g.lin t).comp (f.lin t)
  send e h := g.send e (f.send e h)
  sq e h := by
    simp only [LinearMap.comp_apply,f.sq e h]
    exact g.sq e (f.send (by omega) h)

def zero (D : Action U) (E : Action V) (N : ℕ) : Map D E N where
  lin _ := 0
  send _ _ := Submodule.zero_mem _
  sq _ _ := by simp

theorem run (f : Map D E N) (h : x ∈ D.part n) (e : n+u.sum ≤ N) :
    f.lin (n+u.sum) (D.run n u x) = E.run n u (f.lin n x) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [Action.run_cons,Action.run_cons,List.sum_cons,show n+(a+u.sum) = n+u.sum+a by omega]
    rw [List.sum_cons] at e
    rw [f.sq (by omega) (Action.run_part h _),ih (by omega)]

theorem read (f : Map D E N) (h : Good b N) (g : x ∈ D.part n) (e : n+d ≤ N) (v : ℕ) :
    f.lin (n+d) (D.read b n d x v) = E.read b n d (f.lin n x) v := by
  rw [Action.read,Action.read,vec_map]
  apply vec_congr
  intro i hi
  have t := (h.loc (show d ≤ N by omega) hi).total
  have p := f.run (u := word b d i) g (by omega)
  rwa [t] at p

end Map

namespace Free
variable {l : Frame} {p : ℕ → U} {q : ℕ → V}

theorem map_eval (f : Map D E N) (h : Good b N) (e : t ≤ N) (hp : Fits D l p)
    (hq : ∀ i g, l[i]? = some g → g.1 ≤ t → f.lin g.1 (p i) = q i) (v : ℕ) :
    f.lin t (eval D b t l p v) = eval E b t l q v := by
  induction l generalizing p q v with
  | nil => rw [eval,eval,map_zero]
  | cons g l ih =>
    rw [fits_cons] at hp
    rw [eval,eval,map_add,ih hp.2 (q := next q) (fun i => hq (i+1))]
    congr 1
    rw [partEval,partEval]
    split
    · rename_i r
      have z := f.read h hp.1 (show g.1+(t-g.1) ≤ N by omega) (v % 2 ^ width b t g.1)
      rwa [Nat.add_sub_of_le r,hq 0 g rfl r] at z
    exact map_zero _

theorem eval_null (D : Action U) (b : Book) (t : ℕ) (l : Frame) (v : ℕ) :
    eval D b t l 0 v = 0 := by
  induction l generalizing v with
  | nil => rfl
  | cons g l ih =>
    have n : next (0 : ℕ → U) = 0 := rfl
    simp only [eval,partEval,Action.read,vec,n,Pi.zero_apply,map_zero,ite_self,
      Finset.sum_const_zero,ih,add_zero]

theorem lift_exists (h : Good b N) (hp : Fits D l p) :
    ∃ f : Map (system l) D N, ∀ t ≤ N, ∀ v < 2 ^ size b t l,
      f.lin t (emit b t l v) = eval D b t l p v := by
  have ex (t : ℕ) : ∃ f : Pack →ₗ[F₂] U, t ≤ N → ∀ v < 2 ^ size b t l,
      f (emit b t l v) = eval D b t l p v := by
    by_cases e : t ≤ N
    · obtain ⟨f,hf⟩ := descend_binary (emit_binary b t l) (eval_binary D b t l p) (size b t l)
        (fun v hv q => by rw [emit_zero h e hv q,(eval_binary ..).1])
      exact ⟨f,fun _ => hf⟩
    exact ⟨0,fun r => False.elim (e r)⟩
  choose f hf using ex
  refine ⟨⟨f,?_,?_⟩,hf⟩
  · intro t x e g
    obtain ⟨v,hv,rfl⟩ := emit_surj h e g
    rw [hf _ e v hv]
    exact eval_part h e hp v
  · intro t a x e g
    obtain ⟨v,hv,rfl⟩ := emit_surj h (by omega) g
    rw [← emit_act h e,hf _ e _ (act_lt h e l v),hf _ (by omega) v hv,eval_act h e hp]

def lift (h : Good b N) (hp : Fits D l p) : Map (system l) D N := (lift_exists h hp).choose

theorem lift_eval (h : Good b N) (hp : Fits D l p) (e : t ≤ N) (hv : v < 2 ^ size b t l) :
    (lift h hp).lin t (emit b t l v) = eval D b t l p v := (lift_exists h hp).choose_spec t e v hv

end Free

end Barratt.Steen

end
