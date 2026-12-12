import Barratt.Sym.Table

/-! Hirsch's formula makes right cup-one multiplication a strict
derivation on tuple cochains. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T : Obj} {X : Type}
theorem hirsch_lists (u v w : Co X F₂) :
    higher 1 (cup u v) w = cup (higher 1 u w) v + cup u (higher 1 v w) := by
  have one (a : Co X F₂) : scale 1 a = a := funext fun _ => one_mul _
  have split (a b : Co X F₂) (t : F₂) :
      cup a (scale t b) = scale t (cup a b) ∧
        higher 1 (scale t b) w = scale t (higher 1 b w) := by
    rcases binary t with rfl|rfl <;> simp only [scale_zero,zero_higher,cup_zero,one,and_self]
  funext l
  induction l generalizing u with
  | nil => simp
  | cons x l ih =>
    have e : higher 1 u w [x] = 0 := by rw [higher_cons]; simp
    rw [higher_cons,higher_zero,front_cup,cup_right_add,higher_add,(split _ _ _).1,
      (split w _ _).2]
    simp only [Pi.add_apply,ih]
    rw [cup_cons (higher 1 u w),e,zero_mul,zero_add,front_higher,higher_zero,cup_add,
      Pi.add_apply,cup_assoc,cup_cons u,higher_cons v,higher_zero]
    simp only [scale_apply,mul_add]
    abel

theorem hirsch (u v w : Op S) :
    mult 1 (mult 0 u v) w = mult 0 (mult 1 u w) v + mult 0 u (mult 1 v w) := by
  apply op_ext
  intro X x
  simp only [eval_mult,eval_add,higher_zero,hirsch_lists]

theorem assoc (u v w : Op S) :
    mult 0 (mult 0 u v) w = mult 0 u (mult 0 v w) := by
  apply op_ext
  intro X x
  simp only [eval_mult,higher_zero,cup_assoc]

theorem diff_mult_succ (i : ℕ) (u v : Op S) :
    diff (mult (i+1) u v) = mult i u v + mult i v u +
      mult (i+1) (diff u) v + mult (i+1) u (diff v) := by
  apply op_ext; intro X x; simp only [eval_diff,eval_mult,eval_add,d_higher]

end Barratt.Sym

end

/-! Free graded rows over tuple cochains. The index of a row
records the degree of its basis vector. -/
noncomputable section
namespace Barratt.Sym
open AS


structure Shape where
  idx : Type
  wt : idx → ℕ

abbrev Row (L : Shape) (S : Obj) := L.idx → Op S

variable {S T P U : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {u v w : Row L S} {x y : Op S}

def Sized (n : ℕ) (u : Row L S) := ∀ a, Grade n (L.wt a) (u a)

def rt (u : Row L S) (x : Op S) : Row L S := fun a => mult 0 (u a) x
def ht (u : Row L S) (x : Op S) : Row L S := fun a => mult 1 (u a) x
def rpre (f : Raw T S) (u : Row L S) : Row L T := fun a => f.pre (u a)

theorem row_cancel (u : Row L S) : u+u = 0 := funext fun _ => cancel _
theorem row_rev : u+v = 0 ↔ u = v := by
  constructor
  · intro h; exact add_right_cancel (h.trans (row_cancel v).symm)
  · rintro rfl; exact row_cancel _

theorem Sized.zero (L : Shape) (S : Obj) (n : ℕ) : Sized n (0 : Row L S) :=
  fun _ => Grade.zero _ _ _
theorem Sized.add (h : Sized n u) (g : Sized n v) : Sized n (u+v) :=
  fun a => (h a).add (g a)
theorem Sized.rpre (h : Sized n u) (f : Raw T S) : Sized n (Sym.rpre f u) :=
  fun a => (h a).pre _
theorem Sized.vanish (h : Sized 0 u) : u = 0 := funext fun a => (h a).to_zero (Nat.zero_le _)

theorem Grade.rt {z : Op S} (h : Grade n k z) (g : Degree d x) :
    Grade (n+d) k (mult 0 z x) := by
  rcases h.cases with rfl|⟨j,hj,h⟩
  · rw [zero_mult]; exact Grade.zero _ _ _
  exact (h.mult g 0).grade (by omega)
theorem Grade.ht {z : Op S} (h : Grade n k z) (g : Degree (d+1) x) :
    Grade (n+d) k (mult 1 z x) := by
  rcases h.cases with rfl|⟨j,hj,h⟩
  · rw [zero_mult]; exact Grade.zero _ _ _
  exact (h.mult g 1).grade (by omega)

theorem Sized.rt (h : Sized n u) (g : Degree d x) : Sized (n+d) (Sym.rt u x) :=
  fun a => (h a).rt g
theorem Sized.ht (h : Sized n u) (g : Degree (d+1) x) : Sized (n+d) (Sym.ht u x) :=
  fun a => (h a).ht g

theorem rt_add (u v : Row L S) (x : Op S) : rt (u+v) x = rt u x + rt v x :=
  funext fun _ => mult_add _ _ _ _
theorem rt_right_add (u : Row L S) (x y : Op S) : rt u (x+y) = rt u x + rt u y :=
  funext fun _ => mult_right_add _ _ _ _
theorem ht_add (u v : Row L S) (x : Op S) : ht (u+v) x = ht u x + ht v x :=
  funext fun _ => mult_add _ _ _ _
@[simp] theorem rt_zero (u : Row L S) : rt u 0 = 0 := funext fun _ => mult_zero _ _
@[simp] theorem zero_rt (x : Op S) : rt (0 : Row L S) x = 0 := funext fun _ => zero_mult _ _
@[simp] theorem zero_ht (x : Op S) : ht (0 : Row L S) x = 0 := funext fun _ => zero_mult _ _
theorem rt_assoc (u : Row L S) (x y : Op S) : rt (rt u x) y = rt u (mult 0 x y) :=
  funext fun _ => assoc _ _ _
theorem ht_rt (u : Row L S) (x y : Op S) :
    ht (rt u x) y = rt (ht u y) x + rt u (mult 1 x y) :=
  funext fun _ => hirsch _ _ _
theorem rpre_rt (f : Raw T S) (u : Row L S) (x : Op S) :
    rpre f (rt u x) = rt (rpre f u) (f.pre x) := funext fun _ => f.pre_mult _ _ _
theorem rpre_ht (f : Raw T S) (u : Row L S) (x : Op S) :
    rpre f (ht u x) = ht (rpre f u) (f.pre x) := funext fun _ => f.pre_mult _ _ _
@[simp] theorem rpre_zero (f : Raw T S) : rpre f (0 : Row L S) = 0 := rfl
theorem rpre_add (f : Raw T S) (u v : Row L S) : rpre f (u+v) = rpre f u + rpre f v := rfl

theorem Degree.pre (h : Degree n x) (f : Raw T S) : Degree n (f.pre x) := by
  intro X x; rw [Raw.eval_pre]; exact h _

end Barratt.Sym

end

/-! Block rows and shifted weights for an iterated cone. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T P U : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {u v w : Row L S} {x y : Op S}

def Shape.more (L : Shape) (d : ℕ) : Shape :=
  ⟨L.idx ⊕ L.idx,Sum.elim L.wt (fun a => L.wt a+d)⟩

def join (d : ℕ) (u v : Row L S) : Row (L.more d) S := Sum.elim u v
def lo (z : Row (L.more d) S) : Row L S := fun a => z (.inl a)
def hi (z : Row (L.more d) S) : Row L S := fun a => z (.inr a)

@[simp] theorem lo_join (d : ℕ) (u v : Row L S) : lo (join d u v) = u := rfl
@[simp] theorem hi_join (d : ℕ) (u v : Row L S) : hi (join d u v) = v := rfl

variable {z z' : Row (L.more d) S}
theorem join_ext (h : lo z = lo z') (g : hi z = hi z') : z = z' := by
  funext a
  rcases a with a|a
  · exact congrFun h a
  · exact congrFun g a

@[simp] theorem join_pair (z : Row (L.more d) S) : join d (lo z) (hi z) = z :=
  join_ext rfl rfl
@[simp] theorem join_zero (d : ℕ) : join d (0 : Row L S) 0 = 0 := join_ext rfl rfl
theorem join_add (d : ℕ) (u v u' v' : Row L S) :
    join d (u+u') (v+v') = join d u v + join d u' v' := join_ext rfl rfl

@[simp] theorem lo_zero : lo (0 : Row (L.more d) S) = 0 := rfl
@[simp] theorem hi_zero : hi (0 : Row (L.more d) S) = 0 := rfl
theorem lo_add (z y : Row (L.more d) S) : lo (z+y) = lo z + lo y := rfl
theorem hi_add (z y : Row (L.more d) S) : hi (z+y) = hi z + hi y := rfl

theorem Sized.lo (h : Sized n z) : Sized n (Sym.lo z) := fun a => h (.inl a)
theorem Sized.hi (h : Sized n z) : Sized (n-d) (Sym.hi z) := by
  intro a j hj x
  exact h (.inr a) j (by change j = 0 ∨ j+(L.wt a+d) ≠ n; omega) x

theorem Sized.join (h : Sized n u) (g : Sized (n-d) v) : Sized n (Sym.join d u v) := by
  rintro (a|a)
  · exact h a
  · intro j hj x
    change j = 0 ∨ j+(L.wt a+d) ≠ n at hj
    exact g a j (by omega) x

theorem Sized.hi_cases (h : Sized n z) :
    Sym.hi z = 0 ∨ ∃ j, n = j+d ∧ Sized j (Sym.hi z) := by
  by_cases e : d ≤ n
  · exact Or.inr ⟨n-d,by omega,h.hi⟩
  · exact Or.inl (Sized.vanish (by simpa only [Nat.sub_eq_zero_of_le (by omega : n ≤ d)] using h.hi))

theorem lo_rt (z : Row (L.more d) S) (x : Op S) : lo (rt z x) = rt (lo z) x := rfl
theorem hi_rt (z : Row (L.more d) S) (x : Op S) : hi (rt z x) = rt (hi z) x := rfl
theorem lo_pre (f : Raw T S) (z : Row (L.more d) S) : lo (rpre f z) = rpre f (lo z) := rfl
theorem hi_pre (f : Raw T S) (z : Row (L.more d) S) : hi (rpre f z) = rpre f (hi z) := rfl

end Barratt.Sym

end

/-! A differential on free rows and the chain map for adjoining
one transgressive generator. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T P U : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {u v w : Row L S} {x y : Op S}

structure DG (L : Shape) (S : Obj) where
  D : Row L S → Row L S
  add : ∀ u v, D (u+v) = D u + D v
  fits : ∀ {n u}, Sized n u → Sized (n+1) (D u)
  square : ∀ {n u}, Sized n u → D (D u) = 0
  leibniz : ∀ {n d u x}, Sized n u → Degree d x → D (rt u x) = rt (D u) x + rt u (diff x)

namespace DG
variable (M : DG L S)

@[simp] theorem zero : M.D 0 = 0 := by
  have g := M.add 0 0
  rwa [zero_add,row_cancel] at g

def action (x : Op S) (u : Row L S) :=
  rt u x + M.D (ht u x) + ht (M.D u) x

theorem action_add (x : Op S) (u v : Row L S) :
    M.action x (u+v) = M.action x u + M.action x v := by
  simp only [action,rt_add,ht_add,M.add]; abel

@[simp] theorem action_zero (x : Op S) : M.action x 0 = 0 := by simp [action]

theorem action_fits (h : Sized n u) (g : Degree (d+1) x) :
    Sized (n+d+1) (M.action x u) := by
  exact ((show Sized (n+d+1) _ by rw [add_assoc]; exact h.rt g).add
    (M.fits (h.ht g))).add (show Sized (n+d+1) _ by
      rw [show n+d+1 = n+1+d by omega]; exact (M.fits h).ht g)

theorem action_chain (h : Sized n u) (g : Degree (d+1) x) (e : diff x = 0) :
    M.D (M.action x u) = M.action x (M.D u) := by
  rw [action,action,M.add,M.add,M.square (h.ht g),M.leibniz h g,e,rt_zero,
    M.square h,zero_ht,add_zero,add_zero,add_zero]

theorem action_right (h : Sized n u) (g : Degree (d+1) x) (e : diff x = 0)
    (hy : Degree m y) : M.action x (rt u y) = rt (M.action x u) y := by
  have t : Degree (m+d) (mult 1 y x) := by
    rw [show m+d = m+(d+1)-1 by omega]; exact hy.mult g 1
  simp only [action,ht_rt,M.add,M.leibniz (h.ht g) hy,M.leibniz h t,M.leibniz h hy,
    ht_add,rt_add,rt_assoc,diff_mult_succ,e,mult_zero,add_zero,rt_right_add]
  funext a i z
  simp only [Pi.add_apply]
  grind

def shift (x t : Op S) (u : Row L S) := rt u t + ht u x

theorem shift_chain (h : Sized n u) (ht' : Degree d y) (e : diff y = x) :
    M.D (shift x y u) + shift x y (M.D u) = M.action x u := by
  rw [shift,shift,M.add,M.leibniz h ht',e,action]
  funext a i z; simp only [Pi.add_apply]; grind

theorem action_cycle (hu : M.D u = 0) (x : Op S) :
    M.action x u = rt u x + M.D (ht u x) := by
  rw [action,hu,zero_ht,add_zero]

end DG

end Barratt.Sym

end

/-! Adjoining a generator with a prescribed differential,
preserving the right action of base cochains. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T P U : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {u v w : Row L S} {x y : Op S}

structure Datum (S : Obj) (d : ℕ) where
  x : Op S
  dim : Degree (d+1) x
  closed : diff x = 0

def Datum.pre (A : Datum S d) (f : Raw T S) : Datum T d :=
  ⟨f.pre A.x,A.dim.pre f,by rw [← Raw.pre_diff,A.closed,Raw.pre_zero]⟩

namespace DG
variable (M : DG L S) (A : Datum S d)
def next (z : Row (L.more d) S) :=
  join d (M.D (lo z) + M.action A.x (hi z)) (M.D (hi z))

theorem next_fits {z : Row (L.more d) S} (h : Sized n z) : Sized (n+1) (M.next A z) := by
  unfold next
  rcases h.hi_cases with e|⟨j,rfl,hj⟩
  · rw [e,action_zero,zero,add_zero]
    exact (M.fits h.lo).join (Sized.zero _ _ _)
  · have g : Sized (j+d+1-d) (M.D (hi z)) := by
      rw [show j+d+1-d=j+1 by omega]; exact M.fits hj
    exact ((M.fits h.lo).add (M.action_fits hj A.dim)).join g

theorem next_square {z : Row (L.more d) S} (h : Sized n z) : M.next A (M.next A z) = 0 := by
  simp only [next,lo_join,hi_join,M.add,M.square h.lo,M.square h.hi,
    M.action_chain h.hi A.dim A.closed,zero_add,row_cancel,join_zero]

theorem next_right {z : Row (L.more d) S} (h : Sized n z) (g : Degree m x) :
    M.next A (rt z x) = rt (M.next A z) x + rt z (diff x) := by
  apply join_ext
  · simp only [next,lo_rt,hi_rt,lo_join,M.leibniz h.lo g,M.action_right h.hi A.dim A.closed g,
      lo_add,rt_add]
    abel
  · simp only [next,lo_rt,hi_rt,hi_join,M.leibniz h.hi g,hi_add]

def more : DG (L.more d) S where
  D := M.next A
  add z y := by
    simp only [next,lo_add,hi_add,M.add,M.action_add]
    rw [add_add_add_comm,join_add]
  fits := M.next_fits A
  square := M.next_square A
  leibniz := M.next_right A

theorem more_D (z : Row (L.more d) S) :
    (M.more A).D z = join d (M.D (lo z) + M.action A.x (hi z)) (M.D (hi z)) := rfl
@[simp] theorem more_low (z : Row L S) :
    (M.more A).D (join d z 0) = join d (M.D z) 0 := by simp [more_D]

end DG

end Barratt.Sym

end

/-! Chain comparison with a pullback on which the selected
cocycle becomes a boundary. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T P U : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {u v w : Row L S} {x y : Op S}

structure Witness {S P : Obj} (p : Raw P S) {d : ℕ} (a : Datum S d) where
  y : Op P
  dim : Degree d y
  boundary : diff y = p.pre a.x

structure Link {L : Shape} {S P : Obj} (M : DG L S) (p : Raw P S) where
  J : Row L S → Op P
  add : ∀ u v, J (u+v) = J u + J v
  fits : ∀ {n u}, Sized n u → Grade n 0 (J u)
  chain : ∀ {n u}, Sized n u → diff (J u) = J (M.D u)
  right : ∀ {n d u x}, Sized n u → Degree d x → J (rt u x) = mult 0 (J u) (p.pre x)

namespace Link
variable {M : DG L S} {p : Raw P S} {A : Datum S d} (j : Link M p) (b : Witness p A)

@[simp] theorem zero : j.J 0 = 0 := by
  have g := j.add 0 0
  rwa [zero_add,cancel] at g

def extend (u : Row L S) :=
  mult 0 b.y (j.J u) + mult 1 (j.J u) (p.pre A.x) + j.J (ht u A.x)

theorem extend_add (u v : Row L S) :
    j.extend b (u+v) = j.extend b u + j.extend b v := by
  simp only [extend,j.add,ht_add,mult_right_add,mult_add]; abel

@[simp] theorem extend_zero : j.extend b 0 = 0 := by simp [extend]

theorem extend_fits (h : Sized n u) : Grade (n+d) 0 (j.extend b u) := by
  have g : Grade (n+d) 0 (mult 0 b.y (j.J u)) := by
    rcases (j.fits h).cases with e|⟨k,hk,h⟩
    · rw [e,mult_zero]; exact Grade.zero _ _ _
    · exact (b.dim.mult h 0).grade (by omega)
  exact (g.add ((j.fits h).ht (A.dim.pre p))).add (j.fits (h.ht A.dim))

theorem extend_chain (h : Sized n u) :
    diff (j.extend b u) = j.J (M.action A.x u) + j.extend b (M.D u) := by
  simp only [extend,diff_add,diff_prod (b.dim.grade rfl (i := 0)) (j.fits h),
    diff_mult_succ,b.boundary,j.chain h,← Raw.pre_diff,A.closed,Raw.pre_zero,mult_zero,add_zero,
    j.chain (h.ht A.dim),DG.action,j.add,j.right h A.dim]
  funext k x
  simp only [Pi.add_apply]; grind

theorem extend_right (h : Sized n u) (g : Degree m x) :
    j.extend b (rt u x) = mult 0 (j.extend b u) (p.pre x) := by
  have t : Degree (m+d) (mult 1 x A.x) := by
    rw [show m+d=m+(d+1)-1 by omega]; exact g.mult A.dim 1
  simp only [extend,ht_rt,j.add,j.right h g,j.right (h.ht A.dim) g,j.right h t,
    Raw.pre_mult,hirsch,mult_add,assoc]
  funext k z; simp only [Pi.add_apply]; grind

end Link

end Barratt.Sym

end

/-! Extend the comparison at one step. When the cocycle has
a primitive on the base, the new summand can be read explicitly. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T P U : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {u v w : Row L S} {x y : Op S}

namespace Link
variable {M : DG L S} {p : Raw P S} {A : Datum S d} (j : Link M p) (b : Witness p A)

def more : Link (M.more A) p where
  J z := j.J (lo z) + j.extend b (hi z)
  add z y := by simp only [lo_add,hi_add,j.add,extend_add]; abel
  fits := by
    intro n z h
    apply (j.fits h.lo).add
    rcases h.hi_cases with e|⟨k,rfl,hk⟩
    · rw [e,j.extend_zero]; exact Grade.zero _ _ _
    · exact j.extend_fits b hk
  chain := by
    intro n z h
    rw [diff_add,j.chain h.lo,j.extend_chain b h.hi,DG.more_D,lo_join,hi_join,j.add,add_assoc]
  right := by
    intro n m z x h g
    rw [lo_rt,hi_rt,j.right h.lo g,j.extend_right b h.hi g,mult_add]

theorem more_J (z : Row (L.more d) S) :
    (j.more b).J z = j.J (lo z) + j.extend b (hi z) := rfl
@[simp] theorem more_low (z : Row L S) :
    (j.more b).J (join d z 0) = j.J z := by simp [more_J]

theorem correction (h : Sized n u) (e : M.D u = 0)
    (hy : Degree d y) (ey : diff y = A.x) :
    diff (mult 1 (j.J u) (p.pre y)) =
      (j.more b).J (join d (DG.shift A.x y u) u) +
        mult 0 (b.y + p.pre y) (j.J u) := by
  simp only [more_J,lo_join,hi_join,DG.shift,j.add,extend,j.right h hy,
    diff_mult_succ,j.chain h,e,j.zero,zero_mult,← Raw.pre_diff,ey,mult_add]
  funext k z; simp only [Pi.add_apply,Pi.zero_apply]; grind

end Link

def origin : Shape := ⟨Unit,fun _ => 0⟩
def plain (S : Obj) : DG origin S where
  D v _ := diff (v ())
  add _ _ := funext fun _ => diff_add _ _
  fits h _ := (h ()).diff
  square _ := funext fun _ => diff_diff _
  leibniz h g := funext fun a => by
    cases a
    exact diff_prod (h ()) (g.grade (i := 0) rfl)

def start (p : Raw P S) : Link (plain S) p where
  J v := p.pre (v ())
  add _ _ := rfl
  fits h := (h ()).pre _
  chain _ := (p.pre_diff _).symm
  right _ _ := p.pre_mult _ _ _

end Barratt.Sym

end
