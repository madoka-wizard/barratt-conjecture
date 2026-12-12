import Barratt.Sym.Q.BridgeExact
import Barratt.AS.Axes

/-! Local tuple spaces for Alexander–Spanier cochains.
Finite collections of statements hold on a common refinement. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


open Filter Set Topology

structure Zone (D : Based) where
  patch : D.carrier → Set D.carrier
  near : ∀ x, patch x ∈ 𝓝 x

variable {D : Based}
namespace Zone
variable {a b c : Zone D}

def all (D : Based) : Zone D := ⟨fun _ => univ,fun _ => univ_mem⟩
def meet (a b : Zone D) : Zone D :=
  ⟨fun x => a.patch x ∩ b.patch x,fun x => inter_mem (a.near x) (b.near x)⟩

instance : Preorder (Zone D) where
  le a b := ∀ x, a.patch x ⊆ b.patch x
  le_refl _ _ := Subset.rfl
  le_trans _ _ _ a b x := (a x).trans (b x)

theorem left_le (a b : Zone D) : a.meet b ≤ a := fun _ => inter_subset_left
theorem right_le (a b : Zone D) : a.meet b ≤ b := fun _ => inter_subset_right
theorem le_all (a : Zone D) : a ≤ all D := fun _ => subset_univ _

theorem finite_le {ι : Type} [Finite ι] (z : ι → Zone D) : ∃ t, ∀ i, t ≤ z i := by
  letI := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ t, ∀ i ∈ s, t ≤ z i by
    obtain ⟨t,ht⟩ := this Finset.univ
    exact ⟨t,fun i => ht i (Finset.mem_univ _)⟩
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨all D,by simp⟩
  | insert j s _ ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t.meet (z j),?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|e
    · exact right_le _ _
    · exact (left_le _ _).trans (ht i e)

def Local (a : Zone D) (f : X → D.carrier) := ∃ x, ∀ i, f i ∈ a.patch x

theorem Local.comp {f : X → D.carrier} (h : a.Local f) (g : Y → X) :
    a.Local (f ∘ g) := by
  obtain ⟨x,hx⟩ := h; exact ⟨x,fun i => hx _⟩

theorem Local.mono {f : X → D.carrier} (h : a.Local f) (e : a ≤ b) : b.Local f := by
  obtain ⟨x,hx⟩ := h; exact ⟨x,fun i => e _ (hx _)⟩

def obj (a : Zone D) : Obj where
  el X := {f : X → D.carrier // a.Local f}
  pt := ⟨fun _ => D.pt,D.pt,fun _ => mem_of_mem_nhds (a.near _)⟩
  res g x := ⟨x.1 ∘ g,x.2.comp g⟩
  res_pt _ := rfl
  res_id _ := rfl
  res_res _ _ _ := rfl

theorem clean (a : Zone D) : Table.Clean a.obj :=
  fun _ => Subtype.ext (funext fun i => Fin.elim0 i)

def inc (e : a ≤ b) : Map a.obj b.obj where
  app x := ⟨x.1,x.2.mono e⟩
  base := rfl
  natural _ _ := rfl

theorem inc_id (a : Zone D) : inc (le_refl a) = ident a.obj := rfl
theorem inc_comp (e : a ≤ b) (h : b ≤ c) : (inc e).then (inc h) = inc (e.trans h) := rfl

end Zone

end Barratt.Sym

end

/-! Localizing cochains and extending them by zero on tuples
outside the chosen neighborhoods. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


open Filter Set Topology
variable {D : Based}

namespace Zone
variable {a b c : Zone D}

variable {u v : Co D.carrier F₂}

def loc (a : Zone D) (u : Co D.carrier F₂) : Op a.obj :=
  record (S := a.obj) (fun x => pull x.1 u)

theorem eval_loc (a : Zone D) (u : Co D.carrier F₂) (x : a.obj.el X) :
    eval (a.loc u) x = pull x.1 u := by
  apply eval_record (a := fun {X} (x : a.obj.el X) => pull x.1 u)
  intro X Y g y
  exact (pull_pull g y.1 u).symm

theorem loc_rest (e : a ≤ b) (u : Co D.carrier F₂) : rest (inc e) (b.loc u) = a.loc u := rfl
theorem loc_zero (a : Zone D) : a.loc 0 = 0 := rfl
theorem loc_add (a : Zone D) (u v : Co D.carrier F₂) :
    a.loc (u+v) = a.loc u + a.loc v := rfl
theorem loc_sub (a : Zone D) (u v : Co D.carrier F₂) :
    a.loc (u-v) = a.loc u - a.loc v := rfl
theorem loc_diff (a : Zone D) (u : Co D.carrier F₂) : a.loc (AS.d u) = diff (a.loc u) := by
  apply op_ext
  intro X x; rw [eval_loc,eval_diff,eval_loc,d_pull]

theorem loc_mult (a : Zone D) (u v : Co D.carrier F₂) (i : ℕ) :
    a.loc (higher i u v) = mult i (a.loc u) (a.loc v) := by
  apply op_ext
  intro X x; rw [eval_loc,eval_mult,eval_loc,eval_loc,pull_higher]

theorem loc_cup (a : Zone D) (u v : Co D.carrier F₂) :
    a.loc (cup u v) = mult 0 (a.loc u) (a.loc v) := by
  rw [← higher_zero,loc_mult]

theorem loc_square (a : Zone D) (u : Co D.carrier F₂) (n i : ℕ) :
    a.loc (AS.sq n i u) = square n i (a.loc u) := by
  apply op_ext
  intro X x
  rw [eval_loc,eval_square,eval_loc]
  unfold AS.sq; split <;> simp only [pull_higher,pull_zero]

theorem loc_dim (a : Zone D) (h : Len (n+1) u) : Degree n (a.loc u) := by
  intro X x; rw [eval_loc]; exact h.pull _

theorem loc_red (a : Zone D) (h : Germ D.pt u) : Reduced (a.loc u) := by
  obtain ⟨s,hs,g⟩ := h
  intro X
  rw [eval_loc]
  funext l
  exact g _ (fun x hx => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx; exact mem_of_mem_nhds hs)

open Classical

def back (a : Zone D) (w : Op a.obj) : Co D.carrier F₂ :=
  fun l => if h : a.Local l.get then w l.length ⟨l.get,h⟩ else 0

theorem loc_get (a : Zone D) (u : Co D.carrier F₂) (l : List D.carrier) (h : a.Local l.get) :
    a.loc u l.length ⟨l.get,h⟩ = u l := by
  change u ((List.ofFn id).map l.get) = _
  rw [List.map_ofFn,Function.comp_id,List.ofFn_get]

theorem loc_back (a : Zone D) (w : Op a.obj) : a.loc (a.back w) = w := by
  funext n x
  let l := (List.ofFn (id : Fin n → Fin n)).map x.1
  have E : l = List.ofFn x.1 := by simp [l]
  have F : a.Local l.get := by
    obtain ⟨i,hi⟩ := x.2
    exact ⟨i,fun j => by
      obtain ⟨z,_,e⟩ := List.mem_map.mp (show l.get j ∈ (List.ofFn id).map x.1 from List.get_mem l j)
      rw [← e]; exact hi _⟩
  change a.back w l = w n x
  rw [back,dif_pos F]
  suffices ∀ (m : ℕ) (g : Fin m → D.carrier) (p : a.Local g) (e : m=n),
      (∀ j, g j = x.1 (Fin.cast e j)) → w m ⟨g,p⟩ = w n x by
    apply this _ _ F (by rw [E,List.length_ofFn])
    intro j; simp [l]; rfl
  intro m g p e he
  subst m
  exact congrArg (w n) (Subtype.ext (funext he))

theorem back_dim {w : Op a.obj} (h : Degree n w) : Len (n+1) (a.back w) := by
  intro l hl
  rw [back]; split
  · exact h.grade (i := 0) rfl _ (by omega) _
  · rfl

end Zone

end Barratt.Sym

end

/-! Local vanishing is exactly vanishing on some refinement. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


open Filter Set Topology
variable {D : Based}

namespace Zone
variable {a b c : Zone D}

variable {u v : Co D.carrier F₂}

theorem null_iff : Null u ↔ ∃ a : Zone D, a.loc u = 0 := by
  constructor
  · intro h
    choose p hp vp using h
    let a : Zone D := ⟨p,hp⟩
    refine ⟨a,?_⟩
    apply op_ext
    intro X x
    obtain ⟨z,hz⟩ := x.2
    rw [eval_loc,eval_zero]
    funext l
    exact vp z _ (fun y hy => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy; exact hz i)
  · rintro ⟨a,e⟩ x
    refine ⟨a.patch x,a.near x,?_⟩
    intro l hl
    have H : a.Local l.get := ⟨x,fun i => hl _ (List.get_mem _ _)⟩
    rw [← loc_get a u l H,e]; rfl

theorem eq_loc (e : a.loc u = a.loc v) : Null (u-v) :=
  null_iff.mpr ⟨a,by rw [loc_sub,e,sub_self]⟩

theorem finer (a : Zone D) (h : Null u) : ∃ t : Zone D, t ≤ a ∧ t.loc u = 0 := by
  obtain ⟨b,e⟩ := null_iff.mp h
  exact ⟨_,left_le a b,by rw [← loc_rest (right_le a b),e,rest_zero]⟩

theorem actual (a : Zone D) (h : Closed u) : ∃ t : Zone D, t ≤ a ∧ diff (t.loc u) = 0 := by
  obtain ⟨t,g,e⟩ := finer a h
  exact ⟨t,g,by rw [← loc_diff,e]⟩

theorem red_cycle (a : Zone D) (u : Red D F₂ n) :
    ∃ t : Zone D, t ≤ a ∧ Cycle n (t.loc u.co) := by
  obtain ⟨t,g,e⟩ := actual a u.closed
  exact ⟨t,g,t.loc_dim u.dim,t.loc_red u.base,e⟩

theorem back_closed {w : Op a.obj} (h : diff w = 0) : Closed (a.back w) :=
  null_iff.mpr ⟨a,by rw [loc_diff,loc_back,h]⟩

theorem exact_of_loc (h : cls (a.loc u) = 0) : Exact u := by
  obtain ⟨w,hw⟩ := zero_cls.mp h
  exact ⟨a.back w,eq_loc (a := a) (by rw [loc_diff,loc_back,hw])⟩

theorem refine_exact (a : Zone D) (h : Exact u) :
    ∃ t : Zone D, t ≤ a ∧ cls (t.loc u) = 0 := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨t,g,e⟩ := finer a hv
  rw [loc_sub,sub_eq_zero,loc_diff] at e
  exact ⟨t,g,zero_cls.mpr ⟨_,e.symm⟩⟩

end Zone

end Barratt.Sym

end

/-! A linear comparison with Alexander–Spanier classes. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


open Filter Set Topology
variable {D : Based}

namespace Zone
variable {a b c : Zone D}

variable {u v : Co D.carrier F₂}

def relations (D : Based) : Submodule F₂ (Co D.carrier F₂) where
  carrier := {u | Exact u}
  zero_mem' := Exact.zero
  add_mem' := fun h g => Exact.add h g
  smul_mem' := by
    intro t x e
    rcases binary t with rfl|rfl
    · rw [zero_smul]; exact Exact.zero
    · rw [one_smul]; exact e

abbrev W (D : Based) := Co D.carrier F₂ ⧸ relations D
def val : Co D.carrier F₂ →ₗ[F₂] W D := (relations D).mkQ

theorem val_zero : val u = 0 ↔ Exact u := Submodule.Quotient.mk_eq_zero _
theorem val_eq : val u = val v ↔ Exact (u-v) := Submodule.Quotient.eq _
theorem val_iff : val u = val v ↔ value u = value v := val_eq.trans eq_value.symm

theorem read_exists (a : Zone D) : ∃ f : Classes a.obj →ₗ[F₂] W D,
    ∀ x : Co D.carrier F₂, f (cls (a.loc x)) = val x := by
  obtain ⟨f,h⟩ := Steen.extend_graph (fun t w =>
      ∃ x : Co D.carrier F₂, cls (a.loc x) = t ∧ val x = w)
    ⟨0,by rw [loc_zero,map_zero],map_zero _⟩ (by
      rintro _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩
      exact ⟨x+y,by rw [loc_add,map_add],map_add _ _ _⟩) (by
      rintro _ ⟨x,e,rfl⟩; exact val_zero.mpr (exact_of_loc e))
  exact ⟨f,fun x => h ⟨x,rfl,rfl⟩⟩

def read (a : Zone D) := (read_exists a).choose

theorem read_loc (a : Zone D) (u : Co D.carrier F₂) : a.read (cls (a.loc u)) = val u :=
  (read_exists a).choose_spec _

theorem read_cls (a : Zone D) (w : Op a.obj) : a.read (cls w) = val (a.back w) := by
  rw [← read_loc a,loc_back]

theorem read_inc (e : a ≤ b) (z : Classes b.obj) : a.read (res (inc e) z) = b.read z := by
  obtain ⟨w,rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (differential _)) z
  change a.read (res (inc e) (cls w)) = b.read (cls w)
  rw [← loc_back b w,res_cls,loc_rest,read_loc,read_loc]

theorem read_zero {z : Classes a.obj} (h : a.read z = 0) :
    ∃ t : Zone D, ∃ e : t ≤ a, res (inc e) z = 0 := by
  obtain ⟨w,rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (differential _)) z
  change a.read (cls w) = 0 at h
  obtain ⟨t,e,g⟩ := refine_exact a (val_zero.mp ((read_cls a w).symm.trans h))
  refine ⟨t,e,?_⟩
  change res (inc e) (cls w) = _
  rw [← loc_back a w,res_cls,loc_rest,g]

theorem read_zero_family {ι : Type} [Finite ι] (z : ι → Classes a.obj)
    (h : ∀ i, a.read (z i) = 0) :
    ∃ t : Zone D, ∃ e : t ≤ a, ∀ i, res (inc e) (z i) = 0 := by
  choose v ev gv using fun i => read_zero (h i)
  obtain ⟨t,g⟩ := finite_le v
  refine ⟨t.meet a,right_le _ _,?_⟩
  intro i
  have E := congrArg (res (inc ((left_le t a).trans (g i)))) (gv i)
  rw [map_zero] at E
  obtain ⟨w,ew⟩ := Submodule.mkQ_surjective (LinearMap.range (differential _)) (z i)
  rw [← ew] at E ⊢
  exact E

end Zone

end Barratt.Sym

end

/-! The positive graded pieces computed either by local cycles or
by reduced Alexander–Spanier cocycles. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


open Filter Set Topology
variable {D : Based}

namespace Zone
variable {a b c : Zone D}

variable {x : W D}

def part (D : Based) (n : ℕ) : Submodule F₂ (W D) where
  carrier := {x | ∃ (a : Zone D) (z : Classes a.obj), z ∈ group a.obj n ∧ a.read z = x}
  zero_mem' := ⟨all D,0,(group _ _).zero_mem,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨a,u,hu,rfl⟩ ⟨b,v,hv,rfl⟩
    refine ⟨a.meet b,res (inc (left_le a b)) u + res (inc (right_le a b)) v,?_,
      by rw [map_add,read_inc,read_inc]⟩
    obtain ⟨y,h,rfl⟩ := hu
    obtain ⟨z,g,rfl⟩ := hv
    exact (group _ _).add_mem (h.rest _).mem (g.rest _).mem
  smul_mem' := by
    rintro t _ ⟨a,z,h,rfl⟩
    exact ⟨a,t • z,(group _ _).smul_mem _ h,map_smul _ _ _⟩

theorem read_mem {z : Classes a.obj} (h : z ∈ group a.obj n) : a.read z ∈ part D n :=
  ⟨a,z,h,rfl⟩

theorem val_mem (x : Red D F₂ n) : val x.co ∈ part D n := by
  obtain ⟨a,_,h⟩ := red_cycle (all D) x
  rw [← read_loc a]
  exact read_mem h.mem

theorem red_rep {n : ℕ} (h : x ∈ part D (n+1)) :
    ∃ u : Red D F₂ (n+1), val u.co = x := by
  obtain ⟨a,_,⟨w,hw,rfl⟩,rfl⟩ := h
  obtain ⟨u,eu⟩ := point_class (A := D) (back_dim hw.dim) (back_closed hw.closed)
  exact ⟨u,by rw [read_cls,val_iff,eu]⟩

theorem finite_part (h : Count D (n+1) k) : ((part D (n+1)) : Set (W D)).Finite := by
  obtain ⟨e,he⟩ := h
  choose v hv using fun x : part D (n+1) => red_rep x.2
  have H : Function.Injective (fun x => e (v x)) := by
    intro x y g
    apply Subtype.ext
    rw [← hv,← hv,val_iff]
    exact he _ _ g
  exact Set.finite_coe_iff.mp (Finite.of_injective _ H)

theorem part_empty (h : Vanishes D.carrier F₂ n) (e : x ∈ part D n) : x = 0 := by
  obtain ⟨a,_,⟨w,hw,rfl⟩,rfl⟩ := e
  rw [read_cls,val_zero]
  exact h _ (back_dim hw.dim) (back_closed hw.closed)

theorem represent {n : ℕ} (a : Zone D) (h : x ∈ part D n) :
    ∃ b : Zone D, b ≤ a ∧ ∃ w, Cycle n w ∧ b.read (cls w) = x := by
  obtain ⟨c,_,⟨w,hw,rfl⟩,rfl⟩ := h
  exact ⟨a.meet c,left_le _ _,_,hw.rest (inc (right_le a c)),read_inc (right_le a c) (cls w)⟩

end Zone

end Barratt.Sym

end

/-! Primary operations on the cohomology of germs. Their relations
are inherited from the tuple spaces by common refinement. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


open Filter Set Topology
variable {D : Based}

namespace Zone
variable {a b c : Zone D}

open Steen.Space
variable {z : Classes a.obj}

theorem op_pull (e : a ≤ b) {z : Classes b.obj} (h : z ∈ group b.obj n) (i : ℕ) :
    a.read (op a.obj n i (res (inc e) z)) = b.read (op b.obj n i z) := by
  rw [← Q.op_nat _ h,read_inc]

theorem op_exists (D : Based) (n i : ℕ) :
    ∃ F : W D →ₗ[F₂] W D, ∀ (a : Zone D) (x : Classes a.obj), x ∈ group a.obj n →
      F (a.read x) = a.read (op a.obj n i x) := by
  obtain ⟨F,H⟩ := Steen.extend_graph (fun u v =>
    ∃ (a : Zone D) (x : Classes a.obj), x ∈ group a.obj n ∧ a.read x = u ∧
      a.read (op a.obj n i x) = v)
    ⟨all D,0,(group _ _).zero_mem,map_zero _,by rw [map_zero,map_zero]⟩ (by
      rintro _ _ _ _ ⟨a,x,hx,rfl,rfl⟩ ⟨b,y,hy,rfl,rfl⟩
      refine ⟨a.meet b,res (inc (left_le a b)) x + res (inc (right_le a b)) y,?_,
        by rw [map_add,read_inc,read_inc],by rw [map_add,map_add,op_pull _ hx,op_pull _ hy]⟩
      obtain ⟨u,h,rfl⟩ := hx
      obtain ⟨v,g,rfl⟩ := hy
      exact (group _ _).add_mem (h.rest _).mem (g.rest _).mem) (by
      rintro _ ⟨a,x,hx,e,rfl⟩
      obtain ⟨b,f,g⟩ := read_zero e
      rw [← op_pull f hx,g,map_zero,map_zero])
  exact ⟨F,fun a x h => H ⟨a,x,h,rfl,rfl⟩⟩

def power (D : Based) (n i : ℕ) := (op_exists D n i).choose

theorem power_read (h : z ∈ group a.obj n) (i : ℕ) :
    power D n i (a.read z) = a.read (op a.obj n i z) :=
  (op_exists D n i).choose_spec _ _ h

theorem power_val (u : Red D F₂ n) (i : ℕ) :
    power D n i (val u.co) = val (u.square i).co := by
  obtain ⟨t,_,g⟩ := red_cycle (all D) u
  rw [← read_loc t,power_read g.mem,op_cycle g,← loc_square,read_loc]
  rfl

theorem power_raises {x : W D} (h : x ∈ part D n) (i : ℕ) :
    power D n i x ∈ part D (n+i) := by
  obtain ⟨a,z,hz,rfl⟩ := h
  rw [power_read hz]
  exact read_mem (Q.op_mem hz _)

def action (D : Based) (r : ℕ) : Steen.Action (W D) where
  part n := part D (r+n)
  sq n := power D (r+n)
  idSq := by
    rintro n _ ⟨t,x,hx,rfl⟩
    rw [power_read hx]
    exact congrArg t.read ((Steen.Space.action t.obj r).idSq (n := n) hx)
  raise := by
    intro n x h i
    rw [← add_assoc]
    exact power_raises h _
  relation := by
    rintro n _ ⟨t,x,hx,rfl⟩ p q e
    have H := congrArg t.read ((Steen.Space.action t.obj r).relation (n := n) hx e)
    simp only [Steen.Space.action,map_sum,apply_ite t.read,map_zero,← add_assoc] at H
    rw [← add_assoc,power_read hx,power_read (Q.op_mem hx _),H]
    apply Finset.sum_congr rfl
    intro i _
    rw [← add_assoc,power_read hx,power_read (Q.op_mem hx _)]

end Zone

end Barratt.Sym

end
