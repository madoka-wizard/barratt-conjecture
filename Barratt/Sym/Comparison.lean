import Barratt.Sym.Linked
import Mathlib.Algebra.Field.ZMod

/-! Mapping cone of the comparison. The first entry is a
cochain upstairs and the second a row on the base. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Link
variable {S T P : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {M : DG L S} {p : Raw P S} (j : Link M p)

abbrev Race (L : Shape) (S P : Obj) := Op P × Row L S

structure Good (n : ℕ) (z : Race L S P) : Prop where
  fst : Grade n 0 z.1
  snd : Sized (n+1) z.2

-- The grade of a race depends only on the list of weights.
def step (z : Race L S P) : Race L S P := (diff z.1 + j.J z.2,M.D z.2)

variable {z y : Race L S P}

theorem Good.zero (L : Shape) (S P : Obj) (n : ℕ) : Good n (0 : Race L S P) :=
  ⟨Grade.zero _ _ _,Sized.zero _ _ _⟩
theorem Good.add (h : Good n z) (g : Good n y) : Good n (z+y) :=
  ⟨h.fst.add g.fst,h.snd.add g.snd⟩
theorem good_step (h : Good n z) : Good (n+1) (j.step z) :=
  ⟨h.fst.diff.add (j.fits h.snd),M.fits h.snd⟩
@[simp] theorem step_zero : j.step 0 = 0 := by
  refine Prod.ext ?_ M.zero
  change diff 0 + j.J 0 = 0
  rw [diff_zero,j.zero,add_zero]
theorem step_add (z y : Race L S P) : j.step (z+y) = j.step z + j.step y := by
  refine Prod.ext ?_ (M.add _ _)
  simp only [step,Prod.fst_add,Prod.snd_add,diff_add,j.add]
  abel
theorem square (h : Good n z) : j.step (j.step z) = 0 := by
  refine Prod.ext ?_ (M.square h.snd)
  simp only [step,diff_add,diff_diff,j.chain h.snd,zero_add,cancel,Prod.fst_zero]

theorem race_cancel (z : Race L S P) : z+z = 0 := Prod.ext (cancel _) (row_cancel _)
theorem race_rev : z+y = 0 ↔ z = y := by
  constructor
  · intro h; exact add_right_cancel (h.trans (race_cancel y).symm)
  · rintro rfl; exact race_cancel _

def Exact (n : ℕ) : Prop := ∀ z, Good n z → j.step z = 0 →
  ∃ w, Good (n-1) w ∧ j.step w = z
def Bound (n : ℕ) : Prop := ∀ z, Good n z → j.step z = 0 →
  (n = 0 → z = 0) ∧ ∃ w, Good (n-1) w ∧ j.step w = z

def space (L : Shape) (S P : Obj) (n : ℕ) : Submodule F₂ (Race L S P) where
  carrier := {z | Good n z}
  zero_mem' := Good.zero _ _ _ _
  add_mem' := Good.add
  smul_mem' := by
    intro c z hz
    rcases binary c with rfl|rfl
    · rw [zero_smul]; exact Good.zero _ _ _ _
    · rwa [one_smul]

def linear : Race L S P →ₗ[F₂] Race L S P where
  toFun := j.step
  map_add' := j.step_add
  map_smul' t v := by
    change j.step _ = t • j.step v
    rcases binary t with rfl|rfl <;> simp

theorem partial_inverse (n : ℕ) :
    ∃ r : Race L S P →ₗ[F₂] space L S P n,
    ∀ z, Good n z → j.step (r (j.step z)).1 = j.step z := by
  let d := j.linear.comp (space L S P n).subtype
  obtain ⟨g,hg⟩ := d.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr d.surjective_rangeRestrict)
  obtain ⟨r,hr⟩ := g.exists_extend
  refine ⟨r,fun z hz => ?_⟩
  let w : space L S P n := ⟨z,hz⟩
  have t := LinearMap.congr_fun hr (d.rangeRestrict w)
  have e := LinearMap.congr_fun hg (d.rangeRestrict w)
  change r (j.step z) = g (d.rangeRestrict w) at t
  rw [t]
  exact congrArg Subtype.val e

end Link

end Barratt.Sym

end

/-! Boundaries with no augmentation. Keeping the grading in
the witness also handles degree zero and shifts larger than the degree. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T P U : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {u v w : Row L S} {x y : Op S}

def Vanish (n : ℕ) (u : Op S) := ∃ v, Grade (n-1) 0 v ∧ diff v = u
def ClosedAt (n : ℕ) (u : Op S) := Grade n 0 u ∧ diff u = 0

def DG.Bd (M : DG L S) (n : ℕ) (u : Row L S) :=
  ∃ v, Sized (n-1) v ∧ M.D v = u
def DG.Z (M : DG L S) (n : ℕ) (u : Row L S) :=
  Sized n u ∧ M.D u = 0

theorem Vanish.zero (S : Obj) (n : ℕ) : Vanish n (0 : Op S) :=
  ⟨0,Grade.zero _ _ _,diff_zero⟩
theorem Vanish.add (h : Vanish n x) (g : Vanish n y) : Vanish n (x+y) := by
  obtain ⟨a,ha,rfl⟩ := h; obtain ⟨b,hb,rfl⟩ := g
  exact ⟨a+b,ha.add hb,diff_add _ _⟩
theorem Vanish.plus (h : Vanish n x) (g : Vanish n (x+y)) : Vanish n y := by
  simpa only [← add_assoc,cancel,zero_add] using h.add g
theorem Vanish.pre (h : Vanish n x) (f : Raw T S) : Vanish n (f.pre x) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨_,ha.pre f,(f.pre_diff a).symm⟩
theorem Vanish.closed (h : Vanish n x) : ClosedAt n x := by
  obtain ⟨a,ha,rfl⟩ := h
  refine ⟨?_,diff_diff a⟩
  cases n with
  | zero => rw [ha.to_zero (by decide),diff_zero]; exact Grade.zero _ _ _
  | succ n => exact ha.diff
theorem Vanish.first (h : Vanish 1 x) : x = 0 := by
  obtain ⟨a,ha,rfl⟩ := h
  rw [ha.to_zero (by decide),diff_zero]

theorem ClosedAt.zero (S : Obj) (n : ℕ) : ClosedAt n (0 : Op S) :=
  ⟨Grade.zero _ _ _,diff_zero⟩
theorem ClosedAt.pre (h : ClosedAt n x) (f : Raw T S) : ClosedAt n (f.pre x) :=
  ⟨h.1.pre f,by rw [← Raw.pre_diff,h.2,Raw.pre_zero]⟩
theorem ClosedAt.add (h : ClosedAt n x) (g : ClosedAt n y) : ClosedAt n (x+y) :=
  ⟨h.1.add g.1,by rw [diff_add,h.2,g.2,zero_add]⟩

namespace DG
variable {M : DG L S}
theorem Bd.zero (M : DG L S) (n : ℕ) : M.Bd n 0 := ⟨0,Sized.zero _ _ _,M.zero⟩
theorem Bd.add (h : M.Bd n u) (g : M.Bd n v) : M.Bd n (u+v) := by
  obtain ⟨a,ha,rfl⟩ := h; obtain ⟨b,hb,rfl⟩ := g
  exact ⟨a+b,ha.add hb,M.add _ _⟩
theorem Bd.plus (h : M.Bd n u) (g : M.Bd n (u+v)) : M.Bd n v := by
  simpa only [← add_assoc,row_cancel,zero_add] using h.add g
theorem Bd.closed (h : M.Bd n u) : M.Z n u := by
  obtain ⟨a,ha,rfl⟩ := h
  refine ⟨?_,M.square ha⟩
  cases n with
  | zero => rw [ha.vanish,M.zero]; exact Sized.zero _ _ _
  | succ n => exact M.fits ha

theorem Z.zero (M : DG L S) (n : ℕ) : M.Z n 0 := ⟨Sized.zero _ _ _,M.zero⟩
theorem Z.add (h : M.Z n u) (g : M.Z n v) : M.Z n (u+v) :=
  ⟨h.1.add g.1,by rw [M.add,h.2,g.2,zero_add]⟩
theorem Z.rt (h : M.Z n u) (g : Degree d x) (e : diff x = 0) : M.Z (n+d) (Sym.rt u x) :=
  ⟨h.1.rt g,by rw [M.leibniz h.1 g,e,h.2,rt_zero,zero_rt,zero_add]⟩
theorem Bd.rt (h : M.Bd n u) (g : Degree d x) (e : diff x = 0) : M.Bd (n+d) (Sym.rt u x) := by
  obtain ⟨v,hv,rfl⟩ := h
  cases n with
  | zero => rw [hv.vanish,M.zero,zero_rt]; exact Bd.zero _ _
  | succ n =>
    exact ⟨_,by rw [show n+1+d-1=n+d by omega]; exact hv.rt g,
      by rw [M.leibniz hv g,e,rt_zero,add_zero]⟩
end DG

end Barratt.Sym

end

/-! The two cohomological conditions for exactness of a
comparison cone. The one-degree offset is explicit. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Link
variable {S T P : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {M : DG L S} {p : Raw P S} (j : Link M p)

variable {u : Row L S}

def Lift (n : ℕ) := ∀ {x : Op P}, ClosedAt n x →
  ∃ v, M.Z n v ∧ Vanish n (x+j.J v)
def Detect (n : ℕ) := ∀ {u}, M.Z n u → Vanish n (j.J u) → M.Bd n u

theorem on_Z (h : M.Z n u) : ClosedAt n (j.J u) :=
  ⟨j.fits h.1,by rw [j.chain h.1,h.2,j.zero]⟩
theorem on_Bd (h : M.Bd n u) : Vanish n (j.J u) := by
  obtain ⟨v,hv,rfl⟩ := h
  exact ⟨_,j.fits hv,j.chain hv⟩

variable {j}
theorem Bound.lift (h : j.Bound n) : j.Lift n := by
  intro x hx
  cases n with
  | zero =>
    rw [hx.1.to_zero le_rfl]
    exact ⟨0,DG.Z.zero _ _,by rw [j.zero,zero_add]; exact Vanish.zero _ _⟩
  | succ n =>
    have g : Good (n+1) (x,(0 : Row L S)) := ⟨hx.1,Sized.zero _ _ _⟩
    have e : j.step (x,0) = 0 := Prod.ext (by simp [step,hx.2]) M.zero
    obtain ⟨w,hw,ew⟩ := (h _ g e).2
    have he : diff w.1 + j.J w.2 = x := congrArg Prod.fst ew
    exact ⟨w.2,⟨hw.snd,congrArg Prod.snd ew⟩,w.1,hw.fst,
      by rw [← he,add_assoc,cancel,add_zero]⟩

theorem Bound.detect (h : j.Bound n) : j.Detect (n+1) := by
  intro u hu gu
  obtain ⟨v,hv,ev⟩ := gu
  have g : Good n (v,u) := ⟨hv,hu.1⟩
  have e : j.step (v,u) = 0 := Prod.ext (rev_sum.mpr ev) hu.2
  obtain ⟨e0,w,hw,ew⟩ := h _ g e
  cases n with
  | zero =>
    rw [show u = 0 from congrArg Prod.snd (e0 rfl)]
    exact DG.Bd.zero _ _
  | succ n => exact ⟨_,hw.snd,congrArg Prod.snd ew⟩

theorem comparison (l : j.Lift n) (i : j.Detect (n+1)) : j.Bound n := by
  intro z h e
  have a : diff z.1 + j.J z.2 = 0 := congrArg Prod.fst e
  have b : M.D z.2 = 0 := congrArg Prod.snd e
  obtain ⟨v,hv,ev⟩ := i ⟨h.snd,b⟩ ⟨_,h.fst,rev_sum.mp a⟩
  have g : ClosedAt n (z.1 + j.J v) :=
    ⟨h.fst.add (j.fits hv),by rw [diff_add,j.chain hv,ev]; exact a⟩
  obtain ⟨w,hw,x,hx,ex⟩ := l g
  cases n with
  | zero =>
    have e1 : z.1 = 0 := h.fst.to_zero le_rfl
    have e2 : z.2 = 0 := by rw [← ev,hv.vanish,M.zero]
    have ez : z = 0 := Prod.ext e1 e2
    exact ⟨fun _ => ez,0,Good.zero _ _ _ _,j.step_zero.trans ez.symm⟩
  | succ n =>
    refine ⟨by omega,(x,v+w),⟨hx,hv.add hw.1⟩,Prod.ext ?_ ?_⟩
    · change diff x + j.J (v+w) = z.1
      rw [ex,j.add,add_assoc z.1,add_assoc,cancel,add_zero]
    · change M.D (v+w) = z.2
      rw [M.add,ev,hw.2,add_zero]

end Link

end Barratt.Sym

end
