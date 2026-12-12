import Barratt.Sym.Cech.Inject

/-! A one-step suspension theorem in the linear range, and connectivity of
the loop object. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

variable {x x' : Op S} {y : Op (L S)}

theorem flow_congr (h : Cycle (r+1) x) (g : Cycle (r+1) x') (e : cls x = cls x') :
    cls (flow x) = cls (flow x') := by
  obtain ⟨t,_,rt,et⟩ := eq_primitive h g e
  exact eq_cls.mpr ⟨_,by rw [← flow_add,← et,rt.flow_diff]⟩

namespace Cech
variable (a : Law S) (f : FiniteType (L S)) (c : Starts (L S) d) (s : Onto S)

include a f c s in
theorem flow_surj (h : Cycle r y) (l : r < 2*d) :
    ∃ b, Cycle (r+1) b ∧ cls y = cls (flow b) := by
  obtain ⟨b,hb,rb,eb,z⟩ := low_exact a f c s (Cycle.zero S (r+2)) h.dim h.red
    (by rw [flow_zero,h.closed]) l
  exact ⟨b,⟨hb,rb,eb⟩,z⟩

include a f c s in
theorem flow_detect (h : Cycle (r+2) x) (e : cls (flow x) = 0) (l : r < 2*d) :
    cls x = 0 := by
  obtain ⟨v,hv,rv,ev⟩ := primitive h.flow.dim h.flow.red e
  obtain ⟨b,_,_,eb,_⟩ := low_exact a f c s h hv rv ev.symm l
  exact zero_cls.mpr ⟨_,eb⟩

include s in
theorem connected : Starts S 1 := by
  intro i x hi h
  obtain rfl : i = 0 := by omega
  have E : rise x = 0 := by
    funext j z
    cases j with
    | zero =>
      rw [clean_P S z,← eval_all (rise x) _,h.red.rise]; rfl
    | succ j =>
      rw [← eval_all (rise x) z,rise,eval_rest,eval_insert,pull_apply]
      apply h.dim _ (none :: _)
      simp
  have e := diff_rise h.closed
  rw [E,diff_zero] at e
  have ex : x = 0 := by
    apply dest_injective (n := 0) s
    rw [dest,← rest_rest,← e,rest_zero,rest_zero]
  rw [ex,map_zero]

include a f s in
theorem starts (t : Onto (L S)) (h : Starts S (d+1)) : Starts (L S) d := by
  intro r y hr hy
  induction r using Nat.strong_induction_on generalizing y with
  | h r ih =>
    by_cases q : r = 0
    · exact connected t (by omega) hy
    have cs : Starts (L S) r := fun {i} {_} l g => ih i l (by omega) g
    obtain ⟨b,hb,eb⟩ := flow_surj a f cs s hy (by omega)
    rw [eb,flow_congr hb (Cycle.zero S _) (by rw [h (by omega) hb,map_zero]),flow_zero,map_zero]

end Cech

structure Stage (S : Obj) (d : ℕ) where
  law : Law S
  finite : FiniteType S
  clean : Table.Clean S
  onto : Cech.Onto S
  starts : Starts S d

def Stage.next (a : Stage S (d+1)) (h : Cech.Onto (L S)) : Stage (L S) d :=
  ⟨a.law.onL,a.finite.L,clean_L S,h,Cech.starts a.law a.finite.L a.onto h a.starts⟩

end Barratt.Sym

end

/-! Cup products on classes and the reduced coproduct. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

variable {u v u' v' : Op S}

theorem Cycle.commute (h : Cycle p u) (g : Cycle q v) :
    cls (mult 0 u v) = cls (mult 0 v u) := by
  apply eq_cls.mpr
  exact ⟨mult 1 u v,by
    rw [diff_mult_succ 0,h.closed,g.closed,zero_mult,mult_zero,add_zero,add_zero]⟩

theorem Cycle.change_left (c : Table.Clean S) (h : Cycle p u) (h' : Cycle p u')
    (g : Cycle q v) (e : cls u = cls u') :
    cls (mult 0 u v) = cls (mult 0 u' v) := by
  obtain ⟨w,hw,_,ew⟩ := Table.red_primitive c (h.dim.add h'.dim) (h.red.add h'.red)
    (by rw [map_add,e,add_self])
  exact eq_cls.mpr ⟨mult 0 w v,by
    rw [diff_prod hw (g.dim.grade (i := 0) rfl),ew,g.closed,mult_zero,add_zero,mult_add]⟩

theorem Cycle.change_prod (c : Table.Clean S) (h : Cycle p u) (h' : Cycle p u')
    (g : Cycle q v) (g' : Cycle q v') (e : cls u = cls u') (e' : cls v = cls v') :
    cls (mult 0 u v) = cls (mult 0 u' v') := by
  rw [h.change_left c h' g e,h'.commute g,g.change_left c g' h' e',g'.commute h']

theorem Cycle.change_cross {v v' : Op T} (c : Table.Clean S) (c' : Table.Clean T)
    (h : Cycle p u) (h' : Cycle p u') (g : Cycle q v) (g' : Cycle q v')
    (e : cls u = cls u') (e' : cls v = cls v') :
    cls (cross u v) = cls (cross u' v') := by
  exact (h.rest _).change_prod (c.prod c') (h'.rest _) (g.rest _) (g'.rest _)
    (congrArg (res (left S T)) e) (congrArg (res (right S T)) e')

namespace Law
variable (a : Law S)

def cop (a : Law S) (u : Op S) :=
  rest a.plus u + (rest (left S S) u + rest (right S S) u)

theorem cop_add (u v : Op S) : a.cop (u+v) = a.cop u + a.cop v := by
  simp only [cop,rest_add]; abel

theorem cop_cycle (h : Cycle r u) : Cycle r (a.cop u) :=
  (h.rest _).add ((h.rest _).add (h.rest _))

theorem cop_axis (h : Reduced u) : rest (axis S S) (a.cop u) = 0 := by
  have E : (axis S S).then a.plus = ident _ := Map.ext (fun x => a.unitR x)
  rw [cop,rest_add,rest_add,rest_rest,E,rest_id]
  change u + (u + rest (Map.zero S S) u) = 0
  rw [h.zero_map,add_zero,cancel]

theorem cop_other (h : Reduced u) : rest (other S S) (a.cop u) = 0 := by
  have E : (other S S).then a.plus = ident _ := Map.ext (fun x => a.unitL x)
  rw [cop,rest_add,rest_add,rest_rest,E,rest_id]
  change u + (rest (Map.zero S S) u + u) = 0
  rw [h.zero_map,zero_add,cancel]

theorem cop_congr (e : cls u = cls v) : cls (a.cop u) = cls (a.cop v) := by
  simp only [cop,map_add,← res_cls,e]

theorem cop_low (c : Table.Clean S) (f : FiniteType S) (g : Starts S d) (h : Cycle r u)
    (l : r < 2*d) : cls (a.cop u) = 0 := by
  obtain ⟨ι,_,⟨b⟩⟩ := f.table r
  exact b.mixed_lower c c g g (le_refl r) (by omega) (a.cop_cycle h) (a.cop_axis h.red)
    (by rw [a.cop_other h.red,map_zero])

theorem primitive_iff : cls (a.cop u) = 0 ↔
    cls (rest a.plus u) = cls (rest (left S S) u + rest (right S S) u) := by
  rw [cop,map_add,rev_add]

end Law

end Barratt.Sym

end

/-! Sums of homogeneous classes and coordinates for ordered products. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U : Obj} {ι κ : Type} [Fintype ι] {n m i j k d r p q : ℕ}

variable {u v : Op S}

theorem Cycle.scale (h : Cycle p u) (a : F₂) : Cycle p (a • u) := by
  rcases binary a with rfl|rfl
  · rw [zero_smul]; exact Cycle.zero _ _
  · rw [one_smul]; exact h

theorem Cycle.total {z : κ → Op S} (s : Finset κ)
    (h : ∀ i, Cycle p (z i)) : Cycle p (∑ i ∈ s, z i) :=
  ⟨(Grade.sum (n := p+1) (i := 0) s (fun i => (h i).dim.grade rfl)).deg rfl,
    Reduced.sum s (fun i => (h i).red),
    by rw [diff_sum]; exact Finset.sum_eq_zero fun i _ => (h i).closed⟩

theorem mult_sum (k : ℕ) (u : κ → Op S) (v : Op S) (s : Finset κ) :
    mult k (∑ i ∈ s, u i) v = ∑ i ∈ s, mult k (u i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,zero_mult]
  | insert x s h ih => rw [Finset.sum_insert h,Finset.sum_insert h,mult_add,ih]

theorem mult_sum_right (k : ℕ) (u : Op S) (v : κ → Op S) (s : Finset κ) :
    mult k u (∑ i ∈ s, v i) = ∑ i ∈ s, mult k u (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,mult_zero]
  | insert x s h ih => rw [Finset.sum_insert h,Finset.sum_insert h,mult_right_add,ih]

theorem mult_scale (k : ℕ) (a b : F₂) (u v : Op S) :
    mult k (a • u) (b • v) = (a*b) • mult k u v := by
  rcases binary a with rfl|rfl <;> rcases binary b with rfl|rfl <;> simp

def combine (M : ι → ι → F₂) (z : ι → ι → Op S) :=
  ∑ j, ∑ i, M i j • z i j

theorem combine_add (M N : ι → ι → F₂) (z : ι → ι → Op S) :
    combine (M+N) z = combine M z + combine N z := by
  simp only [combine,Pi.add_apply,add_smul,Finset.sum_add_distrib]

@[simp] theorem combine_zero (z : ι → ι → Op S) : combine 0 z = 0 := by
  simp [combine]

theorem combine_flip (M : ι → ι → F₂) (z : ι → ι → Op S) :
    combine (fun i j => M j i) z = combine M (fun i j => z j i) :=
  Finset.sum_comm

namespace Table
variable (b : Table S ι m)

def weigh (z : ι → F₂) := ∑ i, z i • b.cell i

theorem weigh_cycle {z : ι → F₂} (h : ∀ i, p ≠ b.wt i → z i = 0) :
    Cycle p (b.weigh z) := by
  apply Cycle.total
  intro i
  by_cases e : p = b.wt i
  · rw [e]; exact (b.cycle i).scale _
  · rw [h i e,zero_smul]; exact Cycle.zero _ _

theorem weigh_cls (z : ι → F₂) : cls (b.weigh z) = ∑ i, z i • cls (b.cell i) := by
  simp only [weigh,map_sum,map_smul]

def cups (i j : ι) := mult 0 (b.cell i) (b.cell j)
def tensors (i j : ι) := cross (b.cell i) (b.cell j)

theorem weigh_prod (c e : ι → F₂) :
    mult 0 (b.weigh c) (b.weigh e) = combine (fun i j => c i * e j) b.cups := by
  rw [weigh,weigh,mult_sum_right]
  simp only [mult_sum,mult_scale,combine,cups]

def Supported (r : ℕ) (M : ι → ι → F₂) := ∀ i j, b.wt i + b.wt j ≠ r → M i j = 0

theorem Supported.add {b : Table S ι m} {M N : ι → ι → F₂}
    (h : b.Supported r M) (g : b.Supported r N) : b.Supported r (M+N) := by
  intro i j e; simp only [Pi.add_apply,h i j e,g i j e,add_zero]

theorem Supported.flip {b : Table S ι m} {M : ι → ι → F₂}
    (h : b.Supported r M) : b.Supported r (fun i j => M j i) :=
  fun i j e => h j i (by omega)

theorem supported_prod {c e : ι → F₂} (a : ∀ i, p ≠ b.wt i → c i = 0)
    (g : ∀ i, q ≠ b.wt i → e i = 0) (l : p+q = r) :
    b.Supported r (fun i j => c i * e j) := by
  intro i j h
  dsimp only
  by_cases z : p = b.wt i
  · rw [g j (by omega),mul_zero]
  · rw [a i z,zero_mul]

end Table

end Barratt.Sym

end

/-! Independence of the tensors in a fixed total degree. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U : Obj} {ι κ : Type} [Fintype ι] {n m i j k d r p q : ℕ}

namespace Table
variable (b : Table S ι r) {M : ι → ι → F₂}

theorem tensors_pack (M : ι → ι → F₂) :
    combine M b.tensors = b.pack (fun j => b.weigh (fun i => M i j)) := by
  simp only [combine,tensors,pack,weigh,cross,rest_sum,mult_sum,rest_smul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rcases binary (M i j) with h|h <;> simp [h]

theorem tensors_indep (cs : Clean S) (h : b.Supported r M)
    (e : cls (combine M b.tensors) = 0) : ∀ i j, M i j = 0 := by
  have E (j : ι) : ∀ i, r - b.wt j ≠ b.wt i → M i j = 0 :=
    fun i a => h i j (by have := b.small j; omega)
  have hc := fun j => b.weigh_cycle (E j)
  rw [tensors_pack] at e
  have z := Table.independent cs cs (le_refl r)
    (fun j => (hc j).dim.grade (i := b.wt j) (by have := b.small j; omega))
    (fun j => (hc j).closed) e
  intro i j
  apply b.indep _ (E j) _ i
  rw [← b.weigh_cls,z]

theorem tensors_symmetric (cs : Clean S) (h : b.Supported r M)
    (e : cls (combine M b.tensors) + cls (combine (fun i j => M j i) b.tensors) = 0) :
    ∀ i j, M i j = M j i := by
  have g := b.tensors_indep cs (h.add h.flip) (by rw [combine_add,map_add,e])
  intro i j
  have z := g i j
  change M i j + M j i = 0 at z
  exact add_right_cancel (z.trans (show M j i + M j i = 0 by
    rcases binary (M j i) with h'|h' <;> rw [h'] <;> decide).symm)

end Table

end Barratt.Sym

end

/-! Ordered products and additive predicates which kill alternating relations. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U : Obj} {ι κ : Type} [Fintype ι] {n m i j k d r p q : ℕ}

variable {R : Op S → Prop} {u u' v v' w : Op S}

structure AddClosed (R : Op S → Prop) : Prop where
  zero : R 0
  add : ∀ {u v}, R u → R v → R (u+v)

theorem AddClosed.scale (a : AddClosed R) (h : R u) (c : F₂) : R (c • u) := by
  rcases binary c with rfl|rfl
  · rw [zero_smul]; exact a.zero
  · rw [one_smul]; exact h

theorem AddClosed.trans (a : AddClosed R) (h : R (u+v)) (g : R (v+w)) : R (u+w) := by
  have t := a.add h g
  rwa [add_assoc,← add_assoc v v w,cancel,zero_add] at t

theorem AddClosed.total (a : AddClosed R) {z : κ → Op S} (s : Finset κ)
    (h : ∀ i ∈ s, R (z i)) : R (∑ i ∈ s, z i) :=
  Finset.sum_induction z R (fun _ _ h g => a.add h g) a.zero h

def Ordered (S : Obj) (d r : ℕ) (u : Op S) : Prop :=
  ∀ R : Op S → Prop, AddClosed R →
    (∀ p q, d ≤ p → d ≤ q → p+q = r → ∀ v w, Cycle p v → Cycle q w →
      R (mult 0 v w)) → R u

theorem Ordered.closed (S : Obj) (d r : ℕ) : AddClosed (Ordered S d r) :=
  ⟨fun _ a _ => a.zero,fun h g _ a t => a.add (h _ a t) (g _ a t)⟩

theorem Ordered.prod (h : Cycle p u) (g : Cycle q v)
    (a : d ≤ p) (b : d ≤ q) (e : p+q = r) : Ordered S d r (mult 0 u v) :=
  fun _ _ t => t p q a b e u v h g

theorem Ordered.cycle (h : Ordered S d r u) : Cycle r u :=
  h _ ⟨Cycle.zero S r,fun h g => h.add g⟩
    (by rintro p q _ _ rfl _ _ a b; exact a.prod b)

theorem Ordered.vanish (h : Ordered S d r u) (e : r < 2*d) : u = 0 :=
  h (fun u => u = 0) ⟨rfl,by rintro _ _ rfl rfl; rw [add_zero]⟩
    (by intro p q hp hq he; omega)

structure Exterior (S : Obj) (d r : ℕ) (R : Op S → Prop) : Prop extends AddClosed R where
  diag : ∀ {p u}, d ≤ p → p+p = r → Cycle p u → R (mult 0 u u)
  swap : ∀ {p q u v}, d ≤ p → d ≤ q → p+q = r → Cycle p u → Cycle q v →
    R (mult 0 u v + mult 0 v u)
  exactL : ∀ {p q u v}, d ≤ p → d ≤ q → p+q = r → Cycle p u → Cycle q v →
    cls u = 0 → R (mult 0 u v)

theorem Exterior.congr_left (a : Exterior S d r R) (hp : d ≤ p) (hq : d ≤ q) (e : p+q = r)
    (h : Cycle p u) (h' : Cycle p u') (g : Cycle q v) (z : cls u = cls u') :
    R (mult 0 u v + mult 0 u' v) := by
  rw [← mult_add]
  exact a.exactL hp hq e (h.add h') g (by rw [map_add,z,add_self])

theorem Exterior.congr (a : Exterior S d r R) (hp : d ≤ p) (hq : d ≤ q) (e : p+q = r)
    (h : Cycle p u) (h' : Cycle p u') (g : Cycle q v) (g' : Cycle q v')
    (z : cls u = cls u') (z' : cls v = cls v') :
    R (mult 0 u v + mult 0 u' v') :=
  a.trans (a.congr_left hp hq e h h' g z)
    (a.trans (a.swap hp hq e h' g) (a.trans (a.congr_left hq hp (by omega) g g' h' z')
      (a.swap hq hp (by omega) g' h')))

theorem Exterior.coordinates (a : Exterior S d r R) (cs : Table.Clean S)
    (b : Table S ι r) (h : Ordered S d r u) :
    ∃ M, b.Supported r M ∧ R (u + combine M b.cups) ∧ cls u = cls (combine M b.cups) := by
  refine h (fun z => ∃ M, b.Supported r M ∧ R (z + combine M b.cups) ∧
    cls z = cls (combine M b.cups)) ?_ ?_
  · constructor
    · exact ⟨0,fun _ _ _ => rfl,by rw [combine_zero,zero_add]; exact a.zero,by rw [combine_zero]⟩
    · rintro x y ⟨M,hM,gM,eM⟩ ⟨N,hN,gN,eN⟩
      exact ⟨M+N,hM.add hN,by rw [combine_add,add_add_add_comm]; exact a.add gM gN,
        by rw [combine_add,map_add,map_add,eM,eN]⟩
  · intro p q hp hq e x y hx hy
    obtain ⟨c,hc,ec⟩ := b.span (by omega) hx
    obtain ⟨t,ht,et⟩ := b.span (by omega) hy
    rw [← b.weigh_cls] at ec et
    refine ⟨_,b.supported_prod hc ht e,?_,?_⟩
    · rw [← b.weigh_prod]
      exact a.congr hp hq e hx (b.weigh_cycle hc) hy (b.weigh_cycle ht) ec et
    · rw [← b.weigh_prod]
      exact hx.change_prod cs (b.weigh_cycle hc) hy (b.weigh_cycle ht) ec et

end Barratt.Sym

end

/-! Polarization of a homogeneous sum of ordered products. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U : Obj} {ι κ : Type} [Fintype ι] {n m i j k d r p q : ℕ}

namespace Law
variable {u v : Op S} (a : Law S)

theorem cop_prod (cs : Table.Clean S) (h : Cycle p u) (g : Cycle q v)
    (hu : cls (a.cop u) = 0) (hv : cls (a.cop v) = 0) :
    cls (a.cop (mult 0 u v)) = cls (cross u v) + cls (cross v u) := by
  let l := left S S
  let r := right S S
  have E := (h.rest a.plus).change_prod (cs.prod cs) ((h.rest l).add (h.rest r))
    (g.rest a.plus) ((g.rest l).add (g.rest r)) (a.primitive_iff.mp hu) (a.primitive_iff.mp hv)
  rw [cop,map_add,rest_mult,E,mult_add,mult_right_add,mult_right_add,
    map_add,map_add,map_add,map_add,rest_mult,rest_mult,(h.rest r).commute (g.rest l)]
  change _ + (cls (mult 0 (rest l u) (rest l v)) + cls (mult 0 (rest r u) (rest r v))) = _
  rw [show ∀ x y z w : Classes (prod S S), (x+y+(z+w))+(x+w) = y+z by
    intro x y z w
    calc
      _ = y+z+(x+x)+(w+w) := by abel
      _ = _ := by rw [add_self,add_self,add_zero,add_zero]]
  rfl

theorem cop_combine (M : ι → ι → F₂) (z : ι → ι → Op S) :
    cls (a.cop (combine M z)) = ∑ j, ∑ i, M i j • cls (a.cop (z i j)) := by
  simp only [combine,cop,rest_sum,rest_smul,map_add,map_sum,map_smul,smul_add,
    Finset.sum_add_distrib]

theorem cop_cups (cs : Table.Clean S) (fs : FiniteType S) (g : Starts S d)
    (l : r < 3*d) (b : Table S ι r) {M : ι → ι → F₂} (h : b.Supported r M) :
    cls (a.cop (combine M b.cups)) =
    cls (combine M b.tensors) + cls (combine (fun i j => M j i) b.tensors) := by
  rw [cop_combine,combine_flip M b.tensors]
  simp only [combine,map_sum,map_smul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases e : b.wt i + b.wt j = r
  · have hi := b.weight g i
    have hj := b.weight g j
    rw [Table.cups,a.cop_prod cs (b.cycle i) (b.cycle j)
      (a.cop_low cs fs g (b.cycle i) (by omega))
      (a.cop_low cs fs g (b.cycle j) (by omega)),smul_add]; rfl
  · rw [h i j e,zero_smul,zero_smul,zero_smul,add_zero]

end Law

end Barratt.Sym

end

/-! Primitive sums of ordered products are killed by every exterior quotient. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U : Obj} {ι κ : Type} [Fintype ι] {n m i j k d r p q : ℕ}

variable {R : Op S → Prop} {u : Op S}

theorem AddClosed.square (a : AddClosed R) (z : κ → κ → Op S)
    (diag : ∀ i, R (z i i)) (off : ∀ i j, R (z i j + z j i)) (s : Finset κ) :
    R (∑ j ∈ s, ∑ i ∈ s, z i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact a.zero
  | insert j s e ih =>
    rw [Finset.sum_insert e,Finset.sum_insert e]
    have E : (∑ k ∈ s, ∑ i ∈ Insert.insert j s, z i k) =
        (∑ k ∈ s, z j k) + ∑ k ∈ s, ∑ i ∈ s, z i k := by
      simp only [Finset.sum_insert e,Finset.sum_add_distrib]
    rw [E,add_assoc,← add_assoc _ _ (∑ k ∈ s, ∑ i ∈ s, z i k),
      ← Finset.sum_add_distrib]
    exact a.add (diag j) (a.add (a.total _ (fun k _ => off k j)) ih)

theorem Exterior.combine (a : Exterior S d r R) (g : Starts S d) (b : Table S ι r)
    {M : ι → ι → F₂} (h : b.Supported r M) (e : ∀ i j, M i j = M j i) :
    R (Sym.combine M b.cups) := by
  apply a.square (fun i j => M i j • b.cups i j)
  · intro i
    by_cases q : b.wt i + b.wt i = r
    · exact a.scale (a.diag (b.weight g i) q (b.cycle i)) _
    · rw [h i i q,zero_smul]; exact a.zero
  · intro i j
    rw [← e i j,← smul_add]
    by_cases q : b.wt i + b.wt j = r
    · exact a.scale (a.swap (b.weight g i) (b.weight g j) q (b.cycle i) (b.cycle j)) _
    · rw [h i j q,zero_smul]; exact a.zero

theorem Ordered.primitive (h : Ordered S d r u) (cs : Table.Clean S) (fs : FiniteType S)
    (g : Starts S d) (a : Law S) (l : r < 3*d) (e : cls (a.cop u) = 0)
    (z : Exterior S d r R) : R u := by
  obtain ⟨ι,_,⟨b⟩⟩ := fs.table r
  obtain ⟨M,hM,gM,eM⟩ := z.coordinates cs b h
  have E := b.tensors_symmetric cs hM (by rw [← a.cop_cups cs fs g l b hM,← a.cop_congr eM,e])
  have t := z.add gM (z.combine g b hM E)
  rwa [add_assoc,cancel,add_zero] at t

end Barratt.Sym

end
