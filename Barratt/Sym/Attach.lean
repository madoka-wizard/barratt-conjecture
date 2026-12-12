import Barratt.Sym.Principal.Linear
import Barratt.Sym.Q.Param

/-! Simultaneous adjunction of cochain primitives, with a strict
universal property for maps into the resulting space. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


variable {ι : Type} {a : ι → ℕ}

abbrev Gem (a : ι → ℕ) := Grid.obj (fun i => K (a i))
def gen (a : ι → ℕ) (i : ι) : Op (Gem a) :=
  rest (Grid.atIndex (fun j => K (a j)) i) (fund (a i))
theorem gen_cycle (a : ι → ℕ) (i : ι) : Cycle (a i) (gen a i) := (fund_cycle _).rest _
theorem clean_gem (a : ι → ℕ) : Table.Clean (Gem a) := Grid.clean (fun i => clean_K (a i))
theorem finite_gem [Finite ι] (a : ι → ℕ) : FiniteType (Gem a) := Grid.finite (fun i => finite_K (a i))

structure Attach (S : Obj) (a : ι → ℕ) where
  rel : ι → Op S
  cycle : ∀ i, Cycle (a i+1) (rel i)

namespace Attach
variable (b : Attach S a)

abbrev Label (X : Type) :=
  {z : S.el X × (∀ i, Form X (a i)) // ∀ i, AS.d (z.2 i).1 = eval (b.rel i) z.1}

def total : Obj where
  el X := b.Label X
  res f x := ⟨(S.res f x.1.1,fun i => (forms (a i)).res f (x.1.2 i)),by
    intro i
    change AS.d (AS.pull f (x.1.2 i).1) = _
    rw [d_pull,x.2,eval_res]⟩
  pt := ⟨(S.pt,fun _ => ⟨0,Len.zero _⟩),fun i => d_zero.trans (Eq.symm ((b.cycle i).red (X := _)))⟩
  res_pt _ := Subtype.ext (Prod.ext (S.res_pt _) rfl)
  res_id _ := Subtype.ext (Prod.ext (S.res_id _) (funext fun i => (forms (a i)).res_id _))
  res_res _ _ _ := Subtype.ext (Prod.ext (S.res_res _ _ _)
    (funext fun i => (forms (a i)).res_res _ _ _))

def proj : Map b.total S := ⟨fun x => x.1.1,rfl,fun _ _ => rfl⟩
def form (i : ι) : Map b.total (forms (a i)) := ⟨fun x => x.1.2 i,rfl,fun _ _ => rfl⟩
def prim (i : ι) := rest (b.form i) (free (a i))
theorem prim_dim (i : ι) : Degree (a i) (b.prim i) := (free_dim _).rest _
theorem prim_red (i : ι) : Reduced (b.prim i) := (free_red _).rest _
theorem prim_diff (i : ι) : diff (b.prim i) = rest b.proj (b.rel i) := by
  apply op_ext
  intro X x
  rw [eval_diff,prim,eval_rest,eval_free,eval_rest]
  exact x.2 i

def lift (f : Map T S) (p : ι → Op T) (h : ∀ i, Degree (a i) (p i))
    (r : ∀ i, Reduced (p i)) (e : ∀ i, diff (p i) = rest f (b.rel i)) :
    Map T b.total where
  app x := ⟨(f.app x,fun i => ⟨eval (p i) x,h i x⟩),
    fun i => by change AS.d (eval (p i) x) = _; rw [← eval_diff,e,eval_rest]⟩
  base := by
    intro X
    exact Subtype.ext (Prod.ext f.base (funext fun i => Subtype.ext (r i (X := X))))
  natural _ _ := Subtype.ext (Prod.ext (f.natural _ _) (funext fun _ => Subtype.ext (eval_res _ _ _)))

theorem lift_proj (f : Map T S) (p : ι → Op T) (h : ∀ i, Degree (a i) (p i))
    (r : ∀ i, Reduced (p i)) (e : ∀ i, diff (p i) = rest f (b.rel i)) :
    (b.lift f p h r e).then b.proj = f := rfl

theorem lift_prim (f : Map T S) (p : ι → Op T) (h : ∀ i, Degree (a i) (p i))
    (r : ∀ i, Reduced (p i)) (e : ∀ i, diff (p i) = rest f (b.rel i)) (i : ι) :
    rest (b.lift f p h r e) (b.prim i) = p i := describe_free (h i) (r i)

theorem eq (f g : Map T b.total) (e : f.then b.proj = g.then b.proj)
    (h : ∀ i, rest f (b.prim i) = rest g (b.prim i)) : f=g := by
  apply Map.ext
  intro X x
  apply Subtype.ext
  refine Prod.ext (congrArg (fun z => z.app x) e) (funext fun i => ?_)
  have E := describe_eq (f.then (b.form i)) (g.then (b.form i)) (h i)
  exact congrArg (fun z => z.app x) E

end Attach

end Barratt.Sym

end

/-! The projection is a principal bundle under the product of the
representing objects one degree lower. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


variable {ι : Type} {a : ι → ℕ}
namespace Attach
variable (b : Attach S a)

theorem clean (h : Table.Clean S) : Table.Clean b.total :=
  fun x => Subtype.ext (Prod.ext (h x.1.1) (funext fun i => clean_forms (a i) (x.1.2 i)))

theorem finite [Finite ι] (h : FiniteType S) : FiniteType b.total := by
  intro X i
  have := h X
  letI : ∀ j, Finite (Form X (a j)) := fun j => finite_forms (a j) X
  change Finite (b.Label X)
  unfold Label
  infer_instance

def inc : Map (Gem a) b.total where
  app x := ⟨(S.pt,fun i => ⟨(x i).1,(x i).2.1⟩),
    fun i => (x i).2.2.trans (Eq.symm ((b.cycle i).red (X := _)))⟩
  base := rfl
  natural _ _ := Subtype.ext (Prod.ext (S.res_pt _).symm rfl)

theorem inc_proj : b.inc.then b.proj = Map.zero _ _ := rfl

theorem inc_prim (i : ι) : rest b.inc (b.prim i) = gen a i := by
  apply op_ext
  intro X x
  rw [eval_rest,prim,eval_rest,eval_free,gen,eval_rest,eval_fund]; rfl

def bundle (c : Table.Clean S) : Principal where
  base := S
  total := b.total
  fiber := Gem a
  proj := b.proj
  cleanTotal := b.clean c
  cleanFiber := clean_gem a

def translate : Map (prod b.total (Gem a)) b.total where
  app x := ⟨(x.1.1.1,fun i => ⟨(x.1.1.2 i).1 + (x.2 i).1,(x.1.1.2 i).2.add (x.2 i).2.1⟩),
    fun i => by
      change AS.d ((x.1.1.2 i).1 + (x.2 i).1) = _
      rw [d_add,x.1.2,(x.2 i).2.2,add_zero]⟩
  base := Subtype.ext (Prod.ext rfl (funext fun _ => Subtype.ext (zero_add _)))
  natural _ _ := rfl

def offset (x y : b.total.el X) (e : b.proj.app x = b.proj.app y) : (Gem a).el X :=
  fun i => ⟨(x.1.2 i).1+(y.1.2 i).1,(x.1.2 i).2.add (y.1.2 i).2,by
    change x.1.1 = y.1.1 at e
    rw [d_add,x.2,y.2,e,← sub_two,sub_self]⟩

def action (c : Table.Clean S) : Principal.Action (b.bundle c) where
  translate := b.translate
  over ⦃_⦄ _ _ := rfl
  unit ⦃_⦄ x := Subtype.ext (Prod.ext rfl (funext fun i => Subtype.ext (add_zero (x.1.2 i).1)))
  offset ⦃_⦄ x y e := b.offset x y e
  diagonal := by intro X; exact funext fun _ => Subtype.ext (zero_add _)
  natural _ _ _ _ := rfl
  redo ⦃_⦄ x y e := by
    refine Subtype.ext (Prod.ext e (funext fun i => Subtype.ext ?_))
    change (x.1.2 i).1 + ((x.1.2 i).1+(y.1.2 i).1) = (y.1.2 i).1
    rw [← add_assoc,← sub_two (x.1.2 i).1 (x.1.2 i).1,sub_self,zero_add]

theorem action_inc (c : Table.Clean S) : (b.action c).inc = b.inc :=
  Map.ext (fun x => Subtype.ext (Prod.ext rfl (funext fun i => Subtype.ext (zero_add (x i).1))))

theorem onto (c : Table.Clean S) : Principal.Onto (b.bundle c) := by
  intro X x
  by_cases e : Nonempty X
  · obtain ⟨t⟩ := e
    refine ⟨⟨(x,fun i => ⟨front t (eval (b.rel i) x),((b.cycle i).dim x).front t⟩),?_⟩,rfl⟩
    intro i
    have H := front_d (eval (b.rel i) x) t
    rw [(b.cycle i).eval_closed,show front t (0 : Co X F₂) = 0 from rfl,eq_comm,sub_eq_zero] at H
    exact H.symm
  · refine ⟨⟨(x,fun _ => ⟨0,Len.zero _⟩),?_⟩,rfl⟩
    intro i
    change AS.d (0 : Co X F₂) = eval (b.rel i) x
    rw [d_zero]
    funext l
    cases l with
    | nil => exact (((b.cycle i).dim x) [] (by simp)).symm
    | cons t _ => exact False.elim (e ⟨t⟩)

end Attach

end Barratt.Sym

end

/-! Mapping extension, connectivity, and linear-range exactness
for simultaneous primitive adjunctions. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


variable {ι : Type} {a : ι → ℕ}
namespace Attach
variable (b : Attach S a)

theorem lifts (f : Map T S) (e : ∀ i, cls (rest f (b.rel i)) = 0) :
    ∃ g : Map T b.total, g.then b.proj = f := by
  choose v hv rv ev using fun i =>
    primitive ((b.cycle i).dim.rest f) ((b.cycle i).red.rest f) (e i)
  exact ⟨b.lift f v hv rv ev,rfl⟩

theorem flexible (h : Flexible S d) (p : 0 < d) (l : ∀ i, d ≤ a i) :
    Flexible b.total d := by
  intro A B i ca cb hi ha hb f
  obtain ⟨g,eg⟩ := h i ca cb hi ha hb (f.then b.proj)
  have E (j : ι) : diff (rest f (b.prim j)) = rest i (rest g (b.rel j)) := by
    rw [← rest_diff,b.prim_diff,rest_rest,rest_rest,eg]
  choose v hv rv ev vv using fun j => Short.primitive_extension hi ha hb p (l j)
    ((b.cycle j).rest g) ((b.prim_dim j).rest f) ((b.prim_red j).rest f) (E j)
  exact ⟨b.lift g v hv rv ev,b.eq _ _ eg (fun j => by
    rw [← rest_rest,b.lift_prim,vv])⟩

variable [Finite ι] (c : Table.Clean S) (h : Starts S d) (l : ∀ i, d ≤ a i)

include l in
theorem starts_gem : Starts (Gem a) d :=
  Grid.starts (fun i => clean_K (a i)) (fun i => finite_K (a i))
    (fun i {_ _} g => em_starts _ (lt_of_lt_of_le g (l i)))

include c h l in
theorem starts : Starts b.total d :=
  Principal.starts (b.action c) (finite_gem a) (starts_gem l) (b.onto c) h

include c h l in
theorem linear {y : Op b.total} {x : Op S} (hy : Degree r y) (g : Reduced y)
    (e : diff y = rest b.proj x) (t : cls (rest b.inc y) = 0) (p : r < 2*d) :
    ∃ z, Degree r z ∧ Reduced z ∧ diff z = x ∧ cls y = cls (rest b.proj z) :=
  Principal.linear (b.action c) (finite_gem a) (starts_gem l) (b.onto c) h hy g e
    (by rw [b.action_inc]; exact t) p

include c h l in
theorem from_base {y : Op b.total} (hy : Cycle r y) (t : cls (rest b.inc y) = 0)
    (p : r < 2*d) : ∃ z, Cycle r z ∧ cls y = cls (rest b.proj z) := by
  obtain ⟨z,dz,rz,ez,cz⟩ := b.linear c h l hy.dim hy.red
    (x := 0) (by rw [hy.closed,rest_zero]) t p
  exact ⟨_,⟨dz,rz,ez⟩,cz⟩

end Attach

end Barratt.Sym

end

/-! Two sections with cohomologous primitive coordinates induce
the same pullback modulo boundaries on cochains closed over the base. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r q : ℕ}


variable {ι : Type} {a : ι → ℕ}
namespace Attach
variable (b : Attach S a)

abbrev prev (a : ι → ℕ) := fun i => a i - 1
abbrev Params (a : ι → ℕ) := Grid.Params (prev a)
def parameter (a : ι → ℕ) (i : ι) : Op (Params a) :=
  rest (Grid.atIndex (fun j => forms (prev a j)) i) (free (prev a i))
theorem parameter_dim (a : ι → ℕ) (i : ι) : Degree (prev a i) (parameter a i) :=
  (free_dim _).rest _
theorem parameter_red (a : ι → ℕ) (i : ι) : Reduced (parameter a i) :=
  (free_red _).rest _

variable (p : ∀ i, 0 < a i)

include p in
theorem parameter_diff (i : ι) : Degree (a i) (diff (parameter a i)) := by
  have E := (parameter_dim a i).diff
  rw [show prev a i + 1 = a i from Nat.sub_add_cancel (p i)] at E
  exact E

def shiftCo (i : ι) := rest (left b.total (Params a)) (b.prim i) +
  rest (right b.total (Params a)) (diff (parameter a i))

def shift (p : ∀ i, 0 < a i) : Map (prod b.total (Params a)) b.total :=
  b.lift ((left _ _).then b.proj) b.shiftCo
    (fun i => ((b.prim_dim i).rest _).add ((parameter_diff p i).rest _))
    (fun i => ((b.prim_red i).rest _).add ((parameter_red _ i).diff.rest _))
    (fun i => by rw [shiftCo,diff_add,← rest_diff,b.prim_diff,← rest_diff,diff_diff,rest_zero,add_zero]; rfl)

theorem shift_proj : (b.shift p).then b.proj = (left _ _).then b.proj := rfl
theorem shift_prim (i : ι) : rest (b.shift p) (b.prim i) = b.shiftCo i :=
  by rw [shift,b.lift_prim]

theorem shift_axis : (axis _ _).then (b.shift p) = (axis b.total (Params a)).then (left _ _) := by
  apply b.eq
  · rfl
  · intro i
    rw [← rest_rest,shift_prim,shiftCo,rest_add,rest_rest (axis _ _) (right _ _),
      show (axis b.total (Params a)).then (right _ _) = Map.zero _ _ from rfl,
      (parameter_red _ i).diff.zero_map,add_zero]; rfl

theorem shift_factor (f g : Map T b.total) (e : f.then b.proj = g.then b.proj)
    (h : ∀ i, cls (rest f (b.prim i)) = cls (rest g (b.prim i))) :
    ∃ z : Map T (prod b.total (Params a)), z.then (b.shift p) = f ∧ z.then (left _ _) = g := by
  have C (i : ι) : ∃ t, Degree (prev a i) t ∧ Reduced t ∧
      diff t = rest f (b.prim i) + rest g (b.prim i) := by
    have H := ((b.prim_dim i).rest f).add ((b.prim_dim i).rest g)
    have D : Degree (prev a i+1) (rest f (b.prim i) + rest g (b.prim i)) := by
      rw [show prev a i+1 = a i from Nat.sub_add_cancel (p i)]
      exact H
    exact primitive D (((b.prim_red i).rest _).add ((b.prim_red i).rest _))
      (by rw [map_add,h,add_self])
  choose t ht rt et using C
  let v : Map T (Params a) := Grid.assemble fun i => describe (ht i) (rt i)
  have V (i : ι) : rest v (parameter a i) = t i := describe_free (ht i) (rt i)
  refine ⟨g.pair v,b.eq _ _ e.symm ?_,rfl⟩
  intro i
  rw [← rest_rest,b.shift_prim,shiftCo,rest_add]
  change rest g (b.prim i) + rest v (diff (parameter a i)) = _
  rw [rest_diff,V,et,add_left_comm,cancel,add_zero]

include p in
theorem shift_equal [Finite ι] (A : Stages b.total k d) (pr : 0 < r)
    (f g : Map T b.total) (e : f.then b.proj = g.then b.proj)
    (h : ∀ i, cls (rest f (b.prim i)) = cls (rest g (b.prim i)))
    {u : Op (Q.space b.total k)} (hu : Degree (r+k+1) u) (ru : Reduced u)
    {w : Op (Q.space S k)} (du : diff u = rest (Q.induced k b.proj) w) :
    Q.act k f (cls u) = Q.act k g (cls u) := by
  have D := Q.param_equal (prev a) A pr (b.shift p) (left _ _) (b.shift_axis p) hu ru (by
    rw [du,rest_rest,rest_rest,← Q.induced_comp,← Q.induced_comp,b.shift_proj])
  obtain ⟨z,hz,gz⟩ := b.shift_factor p f g e h
  have E := congrArg (Q.act k z) D
  rwa [Q.act_comp,Q.act_comp,hz,gz] at E

end Attach

end Barratt.Sym

end
