import Barratt.Resolution.Module
import Barratt.Sym.Zone
import Barratt.Sym.Attach

/-! Truncation of an action above an absolute degree bound.
All operations landing beyond the cutoff are zero. -/
noncomputable section
namespace Barratt.Steen
open AS

namespace Action

variable {U V : Type} [AddCommGroup U] [Module F₂ U]
  [AddCommGroup V] [Module F₂ V] {n t a c i k d j N : ℕ}

def clip (D : Action U) (d k : ℕ) : Action U where
  part n := if d+n ≤ k then D.part n else ⊥
  sq n i := if d+(n+i) ≤ k then D.sq n i else 0
  idSq := by
    intro n x h
    split at h
    · rename_i e; rw [Nat.add_zero,if_pos e,D.idSq h]
    · rw [Submodule.mem_bot] at h; rw [h,map_zero]
  raise := by
    intro n x h i
    split
    · rename_i e
      rw [if_pos (show d+n ≤ k by omega)] at h
      exact D.raise h _
    · exact Submodule.zero_mem _
  relation := by
    intro n x h a c e
    by_cases q : d+(n+c+a) ≤ k
    · rw [if_pos (show d+n ≤ k by omega)] at h
      rw [if_pos q,if_pos (show d+(n+c) ≤ k by omega),D.relation h e]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [if_pos (show d+(n+i) ≤ k by omega),if_pos (show d+(n+i+(a+c-i)) ≤ k by omega)]
    · rw [if_neg q,LinearMap.zero_apply]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      rw [if_neg (show ¬d+(n+i+(a+c-i)) ≤ k by omega),LinearMap.zero_apply,ite_self]

theorem clip_mem (D : Action U) (h : d+t ≤ k) : (D.clip d k).part t = D.part t :=
  if_pos h

theorem clip_high (D : Action U) (h : k < d+t) : (D.clip d k).part t = ⊥ :=
  if_neg (by omega)

end Action

namespace Map

variable {U V : Type} [AddCommGroup U] [Module F₂ U]
  [AddCommGroup V] [Module F₂ V] {D : Action U} {E : Action V} {n N : ℕ}

def clip (p : Map D E N) (d k : ℕ) : Map D (E.clip d k) N where
  lin t := if d+t ≤ k then p.lin t else 0
  send := by
    intro t x e h
    split
    · rename_i g; rw [Action.clip_mem _ g]; exact p.send e h
    · exact Submodule.zero_mem _
  sq := by
    intro t a x e h
    change _ = (if d+(t+a) ≤ k then E.sq t a else 0) _
    split
    · rename_i g
      rw [if_pos (show d+t ≤ k by omega),p.sq e h]
    · rfl

end Map

end Barratt.Steen

end

/-! Evaluation of a high class by desuspension and passage to germs. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


open Filter Set Topology
variable {D : Based}

namespace Zone
variable {a b c : Zone D}

open Steen.Space
variable {f : Map (susp a.obj k) S} {g : Map (susp b.obj k) T}
  {x : Op S} {z : Classes S}

theorem pull_null (f : Map (susp a.obj k) S) (h : Cycle (n+k) x) (e : cls x = 0) :
    cls (Cof.pull f x) = 0 := by
  cases k with
  | zero => exact (congrArg (res f) e).trans (map_zero _)
  | succ k =>
    obtain ⟨v,_,r,hv⟩ := primitive (n := n+k) h.dim h.red e
    rw [Cof.pull,← hv,rest_diff,des_diff (r.rest f),cls_diff]

theorem eval_exists (f : Map (susp a.obj k) S) (n : ℕ) :
    ∃ F : Classes S →ₗ[F₂] W D, ∀ x, Cycle (n+k) x →
      F (cls x) = a.read (cls (Cof.pull f x)) := by
  obtain ⟨F,H⟩ := Steen.extend_graph (fun u v =>
    ∃ x, Cycle (n+k) x ∧ cls x = u ∧ a.read (cls (Cof.pull f x)) = v)
    ⟨0,Cycle.zero _ _,map_zero _,by rw [Cof.pull,rest_zero,des_zero,map_zero,map_zero]⟩ (by
      rintro _ _ _ _ ⟨x,h,rfl,rfl⟩ ⟨y,e,rfl,rfl⟩
      exact ⟨_,h.add e,map_add _ _ _,by
        rw [Cof.pull,rest_add,des_add,map_add,map_add]; rfl⟩) (by
      rintro _ ⟨x,h,e,rfl⟩
      rw [pull_null f h e,map_zero])
  exact ⟨F,fun x h => H ⟨x,h,rfl,rfl⟩⟩

def compute (f : Map (susp a.obj k) S) (n : ℕ) := (eval_exists f n).choose

theorem compute_cls (f : Map (susp a.obj k) S) (h : Cycle (n+k) x) :
    compute f n (cls x) = a.read (cls (Cof.pull f x)) :=
  (eval_exists f n).choose_spec _ h

theorem compute_mem (f : Map (susp a.obj k) S) (h : z ∈ group S (n+k)) :
    compute f n z ∈ part D n := by
  obtain ⟨x,h,rfl⟩ := h
  rw [compute_cls f h]
  exact read_mem (Cof.pull_cycle h f).mem

theorem compute_sq (f : Map (susp a.obj k) S) (h : z ∈ group S (n+k)) (i : ℕ) :
    compute f (n+i) (op S (n+k) i z) = power D n i (compute f n z) := by
  obtain ⟨x,h,rfl⟩ := h
  have g : Cycle (n+i+k) (square (n+k) i x) := by
    rw [show n+i+k=n+k+i by omega]; exact h.square _
  rw [op_cycle h,compute_cls f g,compute_cls f h,power_read (Cof.pull_cycle h f).mem,
    op_cycle (Cof.pull_cycle h f),Cof.pull,rest_square,des_square (h.dim.rest f) (h.red.rest f)]
  rfl

theorem compute_nat (e : b ≤ a) {p : Map T S}
    (c : g.then p = (suspMap (inc e) k).then f) (h : z ∈ group S (n+k)) :
    compute g n (res p z) = compute f n z := by
  obtain ⟨x,h,rfl⟩ := h
  rw [res_cls,compute_cls g (h.rest p),compute_cls f h,Cof.pull,rest_rest,c,
    ← rest_rest,des_map,← res_cls,read_inc]
  rfl

def evaluate (f : Map (susp a.obj k) S) (d N : ℕ) :
    Steen.Map (Steen.Space.action S (d+k)) (action D d) N where
  lin t := compute f (d+t)
  send := by
    intro t x _ h
    change x ∈ group S (d+k+t) at h
    rw [show d+k+t=d+t+k by omega] at h
    exact compute_mem f h
  sq := by
    intro t i x _ h
    change x ∈ group S (d+k+t) at h
    change compute f (d+(t+i)) (op S (d+k+t) i x) = power D (d+t) i _
    rw [show d+k+t=d+t+k by omega] at h ⊢
    rw [← add_assoc,compute_sq f h]

end Zone

end Barratt.Sym

end

/-! Composition of squares and refinement on mapping cones. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


theorem compose_res (f : Map S T) (g : Map T U) (x : Classes U) :
    res f (res g x) = res (f.then g) x := by
  obtain ⟨u,rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (differential _)) x
  rfl

theorem res_group (f : Map S T) {x : Classes T} (h : x ∈ group T n) :
    res f x ∈ group S n := by
  obtain ⟨u,h,rfl⟩ := h
  exact (h.rest _).mem

theorem Cof.compose_induced {S' T' U' : Obj} {f : Map S S'} {g : Map T T'} {h : Map U U'}
    {i : Map S T} {j : Map T U} {m : Map S U}
    {s : Map S' T'} {t : Map T' U'} {p : Map S' U'}
    (a : f.then s = i.then g) (b : g.then t = j.then h) (c : f.then p = m.then h)
    (e : m = i.then j) (r : p = s.then t) :
    induced c = (induced a).then (induced b) := by
  apply ext
  · rw [induced_base,r]; rfl
  · rw [induced_side,e,Tent.fmap_comp]; rfl

variable {D : Based}
namespace Zone
variable {a b c : Zone D} {f : Map (susp a.obj k) S}
  {z : Classes (Cof.obj f)}

abbrev thin (f : Map (susp a.obj k) S) (e : b ≤ a) := (suspMap (inc e) k).then f

theorem thin_sq (f : Map (susp a.obj k) S) (e : b ≤ a) :
    (thin f e).then (ident S) = (suspMap (inc e) k).then f := rfl

def shrink (f : Map (susp a.obj k) S) (e : b ≤ a) := Cof.induced (thin_sq f e)

theorem shrink_step (f : Map (susp a.obj k) S) (e : b ≤ a) (u : c ≤ b) :
    ∃ p : Map (Cof.obj (thin f (u.trans e))) (Cof.obj (thin f e)),
      shrink f (u.trans e) = p.then (shrink f e) := by
  have E : suspMap (inc (u.trans e)) k = (suspMap (inc u) k).then (suspMap (inc e) k) :=
    susp_comp (inc u) (inc e) k
  have g : (thin f (u.trans e)).then (ident S) = (suspMap (inc u) k).then (thin f e) := by
    unfold thin; rw [E]; rfl
  exact ⟨Cof.induced g,Cof.compose_induced g (thin_sq f e) (thin_sq f (u.trans e)) E rfl⟩

theorem shrink_same (f : Map (susp a.obj k) S) (e : b ≤ a) (u : c ≤ b) :
    thin f (u.trans e) = thin (thin f e) u := by
  unfold thin; rw [← inc_comp u e,susp_comp]; rfl

def Gone (f : Map (susp a.obj k) S) (z : Classes (Cof.obj f)) :=
  ∃ b : Zone D, ∃ e : b ≤ a, res (shrink f e) z = 0

theorem further (e : b ≤ a) (h : res (shrink f e) z = 0) (u : c ≤ b) :
    res (shrink f (u.trans e)) z = 0 := by
  obtain ⟨p,hp⟩ := shrink_step f e u
  rw [hp,← compose_res,h,map_zero]

theorem Gone.add {w : Classes (Cof.obj f)} (h : Gone f z) (g : Gone f w) : Gone f (z+w) := by
  obtain ⟨b,e,r⟩ := h
  obtain ⟨c,u,v⟩ := g
  exact ⟨b.meet c,(left_le _ _).trans e,by
    rw [map_add,further e r (left_le b c),further u v (right_le b c),zero_add]⟩

end Zone

end Barratt.Sym

end

/-! Simultaneous realization and simultaneous nullhomotopies of
finite families after one refinement. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


open Filter Set Topology
variable {D : Based}

namespace Zone
variable {a b c : Zone D}

variable {ι : Type} [Finite ι] {w : ι → ℕ} {u : ι → W D}

theorem realized (h : ∀ i, u i ∈ part D (w i)) (k : ℕ) :
    ∃ (a : Zone D) (f : Map (susp a.obj k) (Gem (fun i => w i + k))),
      ∀ i, compute f (w i) (cls (gen _ i)) = u i := by
  choose v _ x hx ex using fun i => represent (all D) (h i)
  obtain ⟨a,e⟩ := finite_le v
  choose y hy ey using fun i => des_surj ((hx i).rest (inc (e i))) k
  let f := Grid.assemble (A := fun i => K (w i+k)) (fun i => classify (hy i))
  refine ⟨a,f,fun i => ?_⟩
  rw [compute_cls f (gen_cycle (fun i => w i+k) i),Cof.pull,gen,rest_rest,
    show f.then (Grid.atIndex (fun j => K (w j+k)) i) = classify (hy i) from rfl,
    classify_fund,ey,← res_cls,read_inc,ex]

theorem null_family (f : Map (susp a.obj k) S) (x : ι → Op S) (p : ∀ i, 0 < w i)
    (h : ∀ i, Cycle (w i+k) (x i)) (z : ∀ i, compute f (w i) (cls (x i)) = 0) :
    ∃ b : Zone D, ∃ e : b ≤ a, ∀ i, cls (rest ((suspMap (inc e) k).then f) (x i)) = 0 := by
  obtain ⟨b,e,g⟩ := read_zero_family (fun i => cls (Cof.pull f (x i)))
    (fun i => (compute_cls f (h i)).symm.trans (z i))
  refine ⟨b,e,fun i => (des_exact ((h i).rest _) (p i)).mpr ?_⟩
  rw [← rest_rest,des_map]
  exact g i

theorem join_lift (f : Map (susp a.obj k) S) (A : Attach S w) (r : ι → ℕ)
    (e : ∀ i, w i + 1 = r i + k) (p : ∀ i, 0 < r i)
    (z : ∀ i, compute f (r i) (cls (A.rel i)) = 0) :
    ∃ b : Zone D, ∃ l : b ≤ a, ∃ g : Map (susp b.obj k) A.total,
      g.then A.proj = (suspMap (inc l) k).then f := by
  obtain ⟨b,l,u⟩ := null_family f A.rel p (fun i => by rw [← e i]; exact A.cycle i) z
  exact ⟨b,l,A.lifts _ u⟩

end Zone

end Barratt.Sym

end

/-! A probe of the low cohomology and its graded kernel. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


open Filter Set Topology
variable {D : Based}

namespace Zone
variable {a b c : Zone D}

variable {f : Map (susp a.obj 32) S} {z : Classes S} {u : W D}
  {t : ℕ}

abbrev target (D : Based) (d : ℕ) := (action D d).clip d 57

abbrev probe (f : Map (susp a.obj 32) S) (d : ℕ) :
    Steen.Map (Steen.Space.action S (d+32)) (target D d) 58 :=
  (evaluate f d 58).clip d 57

theorem probe_low (f : Map (susp a.obj 32) S) (e : d+t ≤ 57) :
    (probe f d).lin t = compute f (d+t) := if_pos e

theorem probe_high (f : Map (susp a.obj 32) S) (e : 57 < d+t) :
    (probe f d).lin t = 0 := if_neg (by omega)

theorem probe_ker (e : t ≤ 58) :
    z ∈ (probe f d).ker.part t ↔ z ∈ group S (d+t+32) ∧
      (d+t ≤ 57 → compute f (d+t) z = 0) := by
  rw [Steen.Map.mem_ker _ e]
  change z ∈ group S (d+32+t) ∧ _ ↔ _
  rw [show d+32+t=d+t+32 by omega]
  by_cases h : d+t ≤ 57
  · rw [probe_low _ h]; simp only [h,true_implies]
  rw [probe_high _ (by omega)]; simp [h]

theorem probe_onto (f : Map (susp a.obj 32) S) (d : ℕ) :
    (probe f d).Onto ↔ ∀ t, d+t ≤ 57 → ∀ u ∈ part D (d+t),
      ∃ z ∈ group S (d+t+32), compute f (d+t) z = u := by
  constructor
  · intro h t ht u hu
    have H : u ∈ (target D d).part t := by rw [Steen.Action.clip_mem _ ht]; exact hu
    obtain ⟨z,hz,g⟩ := h (by omega) _ H
    change z ∈ group S (d+32+t) at hz
    rw [show d+32+t=d+t+32 by omega] at hz
    rw [probe_low f ht] at g
    exact ⟨z,hz,g⟩
  intro h t _ v hv
  by_cases ht : d+t ≤ 57
  · rw [Steen.Action.clip_mem _ ht] at hv
    obtain ⟨z,hz,g⟩ := h _ ht _ hv
    rw [show d+t+32=d+32+t by omega] at hz
    exact ⟨z,hz,by rw [probe_low f ht,g]⟩
  rw [Steen.Action.clip_high _ (by omega),Submodule.mem_bot] at hv
  exact ⟨0,Submodule.zero_mem _,(map_zero _).trans hv.symm⟩

theorem probe_source (h : (probe f d).Onto) (l : d ≤ n) (r : n ≤ 57)
    (hu : u ∈ part D n) : ∃ z ∈ group S (n+32), compute f n z = u := by
  have E := (probe_onto f d).mp h (n-d) (by omega)
  rw [show d+(n-d) = n by omega] at E
  exact E u hu

theorem probe_kernel (h : z ∈ group S (n+32)) (l : d ≤ n) (r : n ≤ d+58)
    (v : n ≤ 57 → compute f n z = 0) : z ∈ (probe f d).ker.part (n-d) := by
  rw [probe_ker (by omega),show d+(n-d)=n by omega]
  exact ⟨h,v⟩

structure Test (D : Based) : Prop where
  finite : ∀ n, 48 ≤ n → n ≤ 57 → (part D n : Set (W D)).Finite
  gap : ∀ n, (46 ≤ n ∧ n < 48) ∨ n = 50 ∨ n = 51 ∨ n = 54 ∨ n = 55 ∨ (57 < n ∧ n ≤ 102) →
    ∀ x ∈ part D n, x = 0
  top : ∀ x ∈ part D 103, power D 103 1 x = 0

theorem Test.resolved (h : Test D) : Steen.Resolved 58 Steen.bounds (target D 48) := by
  apply Steen.Action.resolution
  · intro t e
    rw [Steen.Action.clip_mem _ (by omega)]
    exact h.finite _ (by omega) (by omega)
  intro t e _ x hx
  rw [Steen.Action.clip_high _ (by omega),Submodule.mem_bot] at hx
  exact hx

end Zone

end Barratt.Sym

end
