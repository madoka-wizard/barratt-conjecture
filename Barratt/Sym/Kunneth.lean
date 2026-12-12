import Barratt.Sym.Represent
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Field.ZMod

/-! Extend a linear partial inverse on the image of the
differential. Its use is confined to the models. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Table
variable {S T U : Obj} {X Y ι : Type} [Fintype ι] {n m k : ℕ}
variable (b : Table T ι m)

theorem partial_inverse (S : Obj) (n : ℕ) :
    ∃ r : Panel S T ι →ₗ[F₂] b.space S n,
    ∀ z, b.Fits n z → b.step (r (b.step z)).1 = b.step z := by
  let d := (b.linear S).comp (b.space S n).subtype
  obtain ⟨g,hg⟩ := d.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr d.surjective_rangeRestrict)
  obtain ⟨r,hr⟩ := g.exists_extend
  refine ⟨r,fun z hz => ?_⟩
  let w : b.space S n := ⟨z,hz⟩
  have t := LinearMap.congr_fun hr (d.rangeRestrict w)
  have e := LinearMap.congr_fun hg (d.rangeRestrict w)
  change r (b.step z) = g (d.rangeRestrict w) at t
  rw [t]
  exact congrArg Subtype.val e

structure Solver (n : ℕ) where
  act : {S : Obj} → Panel S T ι → Panel S T ι
  add : ∀ {S : Obj} (z y : Panel S T ι), act (z+y) = act z + act y
  fits : ∀ {S : Obj} (z : Panel S T ι), b.Fits (n-1) (act z)
  low : ∀ {S : Obj} (z : Panel S T ι), b.Fits n (b.step (act z))
  pre : ∀ {S U : Obj} (f : Raw U S) (z : Panel S T ι), act (change f z) = change f (act z)
  solve : ∀ {S : Obj} (z : Panel S T ι), b.Fits n z → b.step z = 0 → b.step (act z) = z

variable {b}
theorem Solver.zero (b : Table T ι m) : Nonempty (Solver b 0) := by
  refine ⟨⟨fun _ => 0,fun _ _ => (zero_add _).symm,fun _ => Fits.zero _ _ _,
    fun _ => by rw [step_zero]; exact Fits.zero _ _ _,fun _ _ => rfl,?_⟩⟩
  intro S z h e
  rw [step_zero]
  symm
  apply h.detect (Fits.zero _ _ _)
  intro j a x
  rw [change_zero]
  apply model_zero (h.change _)
  rw [← change_step,e,change_zero]


structure Trial (b : Table T ι m) (n : ℕ) (S : Obj) where
  act : Panel S T ι → Panel S T ι
  add : ∀ z y, act (z+y) = act z + act y
  fits : ∀ z, b.Fits n (act z)

theorem Solver.local_lift (r : Solver b n) (S : Obj) :
    ∃ f : Trial b n S, ∀ z, b.Fits n z → f.act (b.step z) = z + b.step (r.act z) := by
  obtain ⟨p,hp⟩ := b.partial_inverse S n
  let f (z : Panel S T ι) := (p z).1 + b.step (r.act (p z).1)
  have hf (z y) : f (z+y) = f z + f y := by
    simp only [f,map_add,Submodule.coe_add,r.add,step_add]
    abel
  refine ⟨⟨f,hf,fun z => ?_⟩,fun z hz => ?_⟩
  · have g : b.Fits n (p z).1 := (p z).2
    exact g.add (r.low _)
  · let w := (p (b.step z)).1
    have g : b.Fits n w := (p (b.step z)).2
    have e : b.step (w+z) = 0 := by rw [step_add,hp z hz,panel_cancel]
    have h := r.solve _ (g.add hz) e
    rw [r.add,step_add] at h
    change w + b.step (r.act w) = z + b.step (r.act z)
    apply (panel_rev _ _).mp
    rw [add_add_add_comm,h,panel_cancel]

end Table

end Barratt.Sym

end

/-! A coordinate of a cochain is evaluation on the representing
simplex. Apply the local linear lifts to those coordinates. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Table
variable {S T U : Obj} {X Y ι : Type} [Fintype ι] {n m k : ℕ}
variable (b : Table T ι m)

variable {b}

abbrev Family (b : Table T ι m) (n : ℕ) := ∀ j, Trial b n (delta (0 : Fin (j+1)))

def blend (f : Family b n) (z : Panel S T ι) : Panel S T ι :=
  (fun j => match j with
    | 0 => fun _ => 0
    | j+1 => fun x => ((f j).act (change (label 0 x.1) z)).1 _ (id,x.2),
   fun a j => match j with
    | 0 => fun _ => 0
    | j+1 => fun x => ((f j).act (change (label 0 x) z)).2 a _ id)

theorem blend_fits (f : Family b n) (z : Panel S T ι) : b.Fits n (blend f z) := by
  constructor
  · intro j h x
    cases j with
    | zero => rfl
    | succ j => exact ((f j).fits _).fst _ h _
  · intro a j h x
    cases j with
    | zero => rfl
    | succ j => exact ((f j).fits _).snd a _ h _
  · funext j x
    cases j with
    | zero => rfl
    | succ j =>
      have h := ((f j).fits (change (label 0 x) z)).axis
      exact congrFun (congrFun h _) id

theorem blend_add (f : Family b n) (z y : Panel S T ι) :
    blend f (z+y) = blend f z + blend f y := by
  apply Prod.ext
  · funext j x
    cases j with
    | zero => exact (zero_add (0 : F₂)).symm
    | succ j => simp only [blend,change_add,Trial.add,Prod.fst_add,Pi.add_apply]
  · funext a j x
    cases j with
    | zero => exact (zero_add (0 : F₂)).symm
    | succ j => simp only [blend,change_add,Trial.add,Prod.snd_add,Pi.add_apply]

theorem blend_pre (f : Family b n) (p : Raw U S) (z : Panel S T ι) :
    blend f (change p z) = change p (blend f z) := by
  apply Prod.ext
  · funext j x
    cases j with
    | zero => rfl
    | succ j => simp only [blend,change_label]; rfl
  · funext a j x
    cases j with
    | zero => rfl
    | succ j => simp only [blend,change_label]; rfl

theorem blend_step (r : Solver b n) (f : Family b n)
    (e : ∀ j z, b.Fits n z → (f j).act (b.step z) = z + b.step (r.act z))
    {z : Panel S T ι} (h : b.Fits n z) :
    blend f (b.step z) = z + b.step (r.act z) := by
  have g := h.add (r.low z)
  have he {j : ℕ} (x : S.el (Fin (j+1))) :
      (f j).act (change (label 0 x) (b.step z)) =
        change (label 0 x) (z + b.step (r.act z)) := by
    rw [change_step,e _ _ (h.change _),r.pre,change_add,change_step]
  apply Prod.ext
  · funext j x
    cases j with
    | zero => exact (g.fst _ (Or.inl rfl) _).symm
    | succ j =>
      simp only [blend,he]
      change (z+b.step (r.act z)).1 _ ((label 0 x.1).app id,x.2) = _
      rw [label_id]; rfl
  · funext a j x
    cases j with
    | zero => exact (g.snd a _ (Or.inl rfl) _).symm
    | succ j =>
      simp only [blend,he]
      change (z+b.step (r.act z)).2 a _ ((label 0 x).app id) = _
      rw [label_id]

end Table

end Barratt.Sym

end

/-! The cone of external multiplication is exact through the
degree to which a basis of the second factor was given. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Table
variable {S T U : Obj} {X Y ι : Type} [Fintype ι] {n m k : ℕ}
variable (b : Table T ι m)

variable {b}

theorem Solver.next (r : Solver b n) (hc : Clean T) (hn : n ≤ m) :
    Nonempty (Solver b (n+1)) := by
  choose f hf using fun j => r.local_lift (delta (0 : Fin (j+1)))
  refine ⟨⟨fun z => blend f z,blend_add f,blend_fits f,fun z => (blend_fits f z).step,
    blend_pre f,?_⟩⟩
  intro S z h e
  apply (blend_fits f z).step.detect h
  intro j a x
  rw [change_step,← blend_pre]
  obtain ⟨w,hw,ew⟩ := model_exact hc hn (h.change (label a x))
    (by rw [← change_step,e,change_zero])
  rw [← ew,blend_step r f hf hw,step_add]
  cases n with
  | zero =>
    have g : b.step (r.act w) = 0 := by
      exact model_zero (r.low w) (r.fits w).square
    rw [g,step_zero,add_zero]
  | succ n => rw [(r.fits w).square,add_zero]

theorem Solver.exists_through (b : Table T ι m) (hc : Clean T) (hn : n ≤ m+1) :
    Nonempty (Solver b n) := by
  induction n with
  | zero => exact Solver.zero b
  | succ n ih =>
    obtain ⟨r⟩ := ih (by omega)
    exact r.next hc (by omega)

theorem solve (hc : Clean T) (hn : n ≤ m) {z : Panel S T ι}
    (h : b.Fits (n+1) z) (e : b.step z = 0) : ∃ w, b.Fits n w ∧ b.step w = z := by
  obtain ⟨r⟩ := Solver.exists_through b hc (Nat.succ_le_succ hn)
  exact ⟨_,r.fits z,r.solve z h e⟩

end Table

end Barratt.Sym

end

/-! Relative Künneth over the two-element field. The first
factor is arbitrary. No dimension bound on its simplices is used. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Table
variable {S T U : Obj} {X Y ι : Type} [Fintype ι] {n m k : ℕ}
variable (b : Table T ι m)

variable {b}

theorem Clean.prod (hs : Clean S) (ht : Clean T) : Clean (Sym.prod S T) :=
  fun x => Prod.ext (hs x.1) (ht x.2)

theorem axis_reduced {u : Op (prod S T)} (h : rest (axis S T) u = 0) : Reduced u := by
  intro X
  have e := congrArg (fun v => eval v (S.pt (X := X))) h
  rw [eval_rest,Map.base,eval_zero] at e
  exact e

theorem relative_primitive (hs : Clean S) (ht : Clean T) {u : Op (prod S T)}
    (h : Grade (n+1) 0 u) (g : rest (axis S T) u = 0) (e : cls u = 0) :
    ∃ w, Grade n 0 w ∧ rest (axis S T) w = 0 ∧ diff w = u := by
  obtain ⟨v,hv,_,ev⟩ := red_primitive (hs.prod ht) (h.deg rfl) (axis_reduced g) e
  refine ⟨v + rest (left S T) (rest (axis S T) v),hv.add ((hv.rest _).rest _),?_,?_⟩
  · rw [rest_add]; exact cancel _
  · rw [diff_add,← rest_diff,← rest_diff,ev,g,rest_zero,add_zero]

theorem expand (b : Table T ι m) (ht : Clean T) (hn : n ≤ m)
    {u : Op (prod S T)} (h : Cycle n u) (g : rest (axis S T) u = 0) :
    ∃ v : ι → Op S, (∀ a, Grade (n+1) (b.wt a) (v a)) ∧ (∀ a, diff (v a) = 0) ∧
      cls u = cls (b.pack v) := by
  have hz : b.Fits (n+1) (u,0) := ⟨h.dim.grade rfl,fun _ => Grade.zero _ _ _,g⟩
  have e : b.step (u,0) = 0 := by
    refine Prod.ext ?_ (funext fun _ => diff_zero)
    change diff u + b.pack (0 : ι → Op S) = 0
    rw [h.closed,pack_zero,zero_add]
  obtain ⟨w,hw,ew⟩ := solve ht hn hz e
  refine ⟨w.2,hw.snd,congrFun (congrArg Prod.snd ew),?_⟩
  have l : diff w.1 + b.pack w.2 = u := congrArg Prod.fst ew
  exact eq_cls.mpr ⟨w.1,by rw [← l,add_assoc,cancel,add_zero]⟩

theorem independent (hs : Clean S) (ht : Clean T) (hn : n ≤ m)
    {v : ι → Op S} (hv : ∀ a, Grade (n+1) (b.wt a) (v a))
    (gv : ∀ a, diff (v a) = 0) (e : cls (b.pack v) = 0) :
    ∀ a, cls (v a) = 0 := by
  obtain ⟨w,hw,gw,ew⟩ := relative_primitive hs ht (b.pack_grade hv) (b.pack_axis v) e
  have hz : b.Fits n (w,v) := ⟨hw,hv,gw⟩
  have ez : b.step (w,v) = 0 := by
    refine Prod.ext ?_ (funext gv)
    change diff w + b.pack v = 0
    rw [ew,cancel]
  obtain ⟨r⟩ := Solver.exists_through b ht (show n ≤ m+1 by omega)
  intro a
  exact zero_cls.mpr ⟨(r.act (w,v)).2 a,congrFun (congrArg Prod.snd (r.solve _ hz ez)) a⟩

end Table

end Barratt.Sym

end
