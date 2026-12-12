import Barratt.Stable.Range

/-! A geometric model for free Steenrod generators in a prescribed
range, by a finite product of universal cocycle objects. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


namespace Model
open Steen.Free
variable {l : Steen.Frame} {j t : ℕ} {u : Pack} {g : ℕ × ℕ}

abbrev Ix (l : Steen.Frame) := Fin l.length
def wt (l : Steen.Frame) (i : Ix l) := (l.get i).1
def degree (l : Steen.Frame) (d : ℕ) (i : Ix l) := d+wt l i
abbrev space (l : Steen.Frame) (d : ℕ) := Gem (degree l d)
abbrev act (l : Steen.Frame) (d : ℕ) := Steen.Space.action (space l d) d

theorem index (i : Ix l) : l[i.val]? = some (l.get i) := List.getElem?_eq_getElem i.isLt

theorem weight (h : Steen.Between (n,m) l) (i : Ix l) : n ≤ wt l i ∧ wt l i ≤ m :=
  h _ (List.get_mem _ _)

theorem at_index (h : l[j]? = some g) : ∃ i : Ix l, j = i.val ∧ g = l.get i := by
  obtain ⟨e,rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨⟨j,e⟩,rfl,rfl⟩

def col (l : Steen.Frame) (d : ℕ) (i : ℕ) : Classes (space l d) :=
  if h : i < l.length then cls (gen (degree l d) ⟨i,h⟩) else 0

theorem fits (l : Steen.Frame) (d : ℕ) : Fits (act l d) l (col l d) := by
  intro j g h
  obtain ⟨i,rfl,rfl⟩ := at_index h
  rw [col,dif_pos i.isLt]
  exact (gen_cycle (degree l d) i).mem

def realize (l : Steen.Frame) (d : ℕ) : Steen.Map (system l) (act l d) 58 :=
  lift Steen.Cert.correct (fits l d)

theorem on_basis (d : ℕ) (i : Ix l) (e : wt l i ≤ 58) :
    (realize l d).lin (wt l i) (basis i.val) = cls (gen (degree l d) i) := by
  rw [wt,realize,lift_basis _ _ (index i) e,col,dif_pos i.isLt]

theorem member (i : Ix l) (e : wt l i ≤ 58) : basis i.val ∈ (system l).part (wt l i) :=
  basis_mem Steen.Cert.correct (index i) e

def coord (l : Steen.Frame) (d : ℕ) (i : Ix l) : Map (space l d) (K (degree l d i)) :=
  Grid.atIndex (fun j => K (degree l d j)) i

theorem run_on_gen (f : Map S (K (d+t))) (w : List ℕ) :
    (Steen.Space.action S d).run t w (res f (cls (fund (d+t)))) =
      res f (Index.atom (d+t) w) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [Steen.Action.run_cons,ih]
    have h := (Index.letter (d+t) w).cycle
    rw [Index.weight] at h
    change Steen.Space.op S (d+(t+w.sum)) i (res f (cls (Index.letter (d+t) w).op)) = _
    rw [← add_assoc,← Q.op_nat _ h.mem,Steen.Space.op_cycle h]
    change _ = res f (cls (square (Index.letter (d+t) w).wt i (Index.letter (d+t) w).op))
    rw [Index.weight]

theorem on_word (d : ℕ) (i : Ix l) (w : List ℕ) (e : wt l i+w.sum ≤ 58) :
    (realize l d).lin (wt l i+w.sum) ((system l).run (wt l i) w (basis i.val)) =
    res (coord l d i) (Index.atom (degree l d i) w) := by
  rw [Steen.Map.run _ (member i (by omega)) e,on_basis d i (by omega)]
  exact run_on_gen (coord l d i) w

end Model

end Barratt.Sym

end

/-! Stable cohomology of a product, with independent projections
back onto each summand of the free module. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


namespace Model
open Steen.Free
variable {l : Steen.Frame} {j t : ℕ} {u : Pack} {g : ℕ × ℕ}

theorem enough (h : 78 ≤ d) (e : t ≤ 58) (i : Ix l) {v : Op (K (degree l d i))}
    (hv : Cycle (d+t) v) :
    ∃ x ∈ (system l).part t, (realize l d).lin t x = res (coord l d i) (cls v) := by
  apply Index.induct_atoms (n := degree l d i) (k := d+t)
    (P := fun z => ∃ x ∈ (system l).part t, (realize l d).lin t x = res (coord l d i) z)
    _ _ _ (by unfold degree; omega) hv
  · exact ⟨0,Submodule.zero_mem _,by rw [map_zero,map_zero]⟩
  · rintro a b ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
    exact ⟨x+y,Submodule.add_mem _ hx hy,by rw [map_add,map_add,ex,ey]⟩
  intro w _ ew
  unfold degree at ew
  have E : wt l i+w.sum=t := by omega
  subst t
  exact ⟨_,Steen.Action.run_part (member i (by omega)) w,on_word d i w e⟩

theorem onto (l : Steen.Frame) (h : 78 ≤ d) : (realize l d).Onto := by
  rintro t e _ ⟨v,hv,rfl⟩
  change Cycle (d+t) v at hv
  let A := fun i => K (degree l d i)
  choose x hx ex using fun i => enough h e i (hv.rest (Grid.put A i))
  refine ⟨∑ i, x i,Submodule.sum_mem _ (fun i _ => hx i),?_⟩
  rw [map_sum,Grid.linear (A := A) (d := d) (fun _ => clean_K _) (fun _ => finite_K _)
    (fun i {_ _} g => em_starts _ (by unfold degree; omega)) hv (by omega)]
  exact Finset.sum_congr rfl fun i _ => ex i

def axis (l : Steen.Frame) (d : ℕ) (i : Ix l) : Map (K (degree l d i)) (space l d) :=
  Grid.put (fun j => K (degree l d j)) i

theorem on_axis (d : ℕ) (i j : Ix l) (w : List ℕ) :
    res (axis l d i) (res (coord l d j) (Index.atom (degree l d j) w)) =
      if j = i then Index.atom (degree l d i) w else 0 := by
  rw [Index.atom,res_cls,res_cls,rest_rest,axis,coord]
  split
  · subst j; rw [Grid.put_self,rest_id]; rfl
  · rename_i h; rw [Grid.put_ne _ h,(Index.letter _ _).cycle.red.zero_map,map_zero]

theorem retract (h : 78 ≤ d) (e : t ≤ 58) (i : Ix l) :
    ∃ F : Classes (space l d) →ₗ[F₂] A,
      ∀ u ∈ (system l).part t, F ((realize l d).lin t u) = u i.val := by
  obtain ⟨p,hp⟩ := Index.assignment (degree l d i) (m := d+t) (by omega) (Index.atom 64)
  refine ⟨p.comp (res (axis l d i)),?_⟩
  intro u hu
  apply generate (P := fun x => p (res (axis l d i) ((realize l d).lin t x)) = x i.val)
    (by omega) hu
  · rw [map_zero,map_zero,map_zero]; rfl
  · intro x y hx hy; rw [map_add,map_add,map_add,hx,hy]; rfl
  intro j g hg w hw ew
  obtain ⟨s,rfl,rfl⟩ := at_index hg
  change wt l s+w.sum = t at ew
  subst t
  rw [show (l.get s).1 = wt l s from rfl,on_word d s w e,on_axis]
  erw [point_run (index s),point]
  split
  · subst s; rw [if_pos rfl,hp _ (hw.mono (by unfold degree; omega)) (by unfold degree; omega)]
  · rename_i a
    rw [if_neg (fun eq => a (Fin.ext eq)),map_zero]

theorem injective (h : 78 ≤ d) (e : t ≤ 58) (hu : u ∈ (system l).part t)
    (z : (realize l d).lin t u = 0) : u = 0 := by
  funext i
  by_cases r : i < l.length
  · obtain ⟨F,hF⟩ := retract h e (l := l) ⟨i,r⟩
    exact (hF u hu).symm.trans (by rw [z,map_zero]; rfl)
  exact outside hu (by omega)

end Model

end Barratt.Sym

end

/-! Compatibility of transgression with the Steenrod action,
using the corrected squares on the chosen primitives. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


namespace Model
open Steen.Free
variable {l : Steen.Frame} {j t : ℕ} {u : Pack} {g : ℕ × ℕ}

variable {ι : Type} {v : ι → ℕ} {b : Attach S v}
  {x x' : Classes S} {y y' : Classes (Gem v)}

def Transfer (b : Attach S v) (n : ℕ) (x : Classes S) (y : Classes (Gem v)) :=
  ∃ (z : Op b.total), Degree n z ∧ Reduced z ∧ ∃ w, Cycle (n+1) w ∧ cls w = x ∧
    diff z = rest b.proj w ∧ cls (rest b.inc z) = y

namespace Transfer

theorem zero (b : Attach S v) (n : ℕ) : Transfer b n 0 0 :=
  ⟨0,Degree.zero _ _,Reduced.zero _,0,Cycle.zero _ _,map_zero _,by rw [diff_zero,rest_zero],
    by rw [rest_zero,map_zero]⟩

theorem add (h : Transfer b n x y) (g : Transfer b n x' y') : Transfer b n (x+x') (y+y') := by
  obtain ⟨z,hz,rz,w,hw,rfl,ez,rfl⟩ := h
  obtain ⟨a,ha,ra,c,hc,rfl,ea,rfl⟩ := g
  exact ⟨_,hz.add ha,rz.add ra,_,hw.add hc,map_add _ _ _,by rw [diff_add,ez,ea,rest_add],
    by rw [rest_add,map_add]⟩

theorem gen_transfer (b : Attach S v) (i : ι) :
    Transfer b (v i) (cls (b.rel i)) (cls (gen v i)) :=
  ⟨_,b.prim_dim i,b.prim_red i,_,b.cycle i,rfl,b.prim_diff i,by rw [b.inc_prim]⟩

theorem square (h : Transfer b n x y) (e : i ≤ n) :
    Transfer b (n+i) (Steen.Space.op S (n+1) i x) (Steen.Space.op (Gem v) n i y) := by
  obtain ⟨z,hz,rz,w,hw,rfl,ez,rfl⟩ := h
  have E : rest b.inc (diff z) = 0 := by rw [ez,rest_rest,b.inc_proj,hw.red.zero_map]
  have F : Cycle n (rest b.inc z) := ⟨hz.rest _,rz.rest _,by rw [← rest_diff,E]⟩
  refine ⟨_,corr_dim hz e,Theta.corr_red rz _ _,Sym.square (n+1) i w,?_,
    (Steen.Space.op_cycle hw i).symm,?_,?_⟩
  · rw [show n+i+1=n+1+i by omega]; exact hw.square i
  · rw [corr_diff hz e,ez,rest_square]
  rw [corr_restrict b.inc E,Steen.Space.op_cycle F]

theorem kills (h : Transfer b n x y) : res b.proj x = 0 := by
  obtain ⟨z,_,_,w,_,rfl,e,_⟩ := h
  rw [res_cls,← e,cls_diff]

theorem cycle (h : Transfer b n 0 y) :
    ∃ z, Cycle n z ∧ cls (rest b.inc z) = y := by
  obtain ⟨z,hz,rz,w,hw,ew,ez,rfl⟩ := h
  obtain ⟨a,da,ra,ea⟩ := primitive hw.dim hw.red ew
  exact ⟨z+rest b.proj a,⟨hz.add (da.rest _),rz.add (ra.rest _),by
    rw [diff_add,ez,← rest_diff,ea,cancel]⟩,by
    rw [rest_add,rest_rest,b.inc_proj,ra.zero_map,add_zero]⟩

variable [Finite ι] (c : Table.Clean S) (s : Starts S d) (bnd : ∀ i, d ≤ v i)

include c s bnd in
theorem boundary (h : Transfer b n x y) (e : n < 2*d) {z : Classes b.total}
    (hz : z ∈ group b.total n) (eq : res b.inc z = y) : x = 0 := by
  obtain ⟨a,ha,ra,w,hw,rfl,ea,rfl⟩ := h
  obtain ⟨z,hz,rfl⟩ := hz
  have g : cls (rest b.inc (z+a)) = 0 := by
    rw [rest_add,map_add,rev_add]; exact eq
  obtain ⟨u,_,_,eu,_⟩ := b.linear c s bnd (hz.dim.add ha) (hz.red.add ra)
    (show diff (z+a) = rest b.proj w by rw [diff_add,hz.closed,zero_add,ea]) g e
  rw [← eu,cls_diff]

end Transfer

end Model

end Barratt.Sym

end

/-! Initial realization of the augmentation of a bounded resolution. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


open Filter Set Topology
variable {D : Based}

namespace Zone
variable {a b c : Zone D}

open Model Steen.Free

structure State (D : Based) (d : ℕ) where
  S : Obj
  stage : Stages S 32 48
  flex : Flexible S 33
  a : Zone D
  f : Map (susp a.obj 32) S
  onto : (probe f d).Onto

abbrev State.more (A : State D d) (cs : List (ℕ × ℕ)) :=
  Steen.Resolved 58 cs (probe A.f d).ker

structure Step (A : State D (d+1)) (B : State D d) where
  π : Map B.S A.S
  refines : B.a ≤ A.a
  square : B.f.then π = (suspMap (inc refines) 32).then A.f
  kill : ∀ {n}, 48 ≤ n → n ≤ 105 → ∀ z ∈ group A.S (n+32),
    (n ≤ 57 → compute A.f n z = 0) → res π z = 0

theorem State.source (A : State D d) (l : d ≤ n) (r : n ≤ 57) {u : W D}
    (hu : u ∈ part D n) : ∃ w, Cycle (n+32) w ∧ compute A.f n (cls w) = u := by
  obtain ⟨_,⟨w,h,rfl⟩,e⟩ := probe_source A.onto l r hu
  exact ⟨w,h,e⟩

theorem Step.nat {A : State D (d+1)} {B : State D d} (e : Step A B)
    {z : Classes A.S} (h : z ∈ group A.S (n+32)) :
    compute B.f n (res e.π z) = compute A.f n z := compute_nat e.refines e.square h

variable {l : Steen.Frame} {cs : List (ℕ × ℕ)}

theorem start_map (hl : Steen.Between (0,9) l)
    (q : Steen.Map (system l) (target D 48) 58) :
    ∃ (a : Zone D) (f : Map (susp a.obj 32) (space l 80)),
    ∀ t ≤ 58, ∀ x ∈ (system l).part t,
      (probe f 48).lin t ((realize l 80).lin t x) = q.lin t x := by
  let u := fun i : Ix l => q.lin (wt l i) (basis i.val)
  have low (i : Ix l) : wt l i ≤ 9 := (weight hl i).2
  have H (i : Ix l) : u i ∈ part D (48+wt l i) := by
    have r := q.send (by have := low i; omega) (member i (by have := low i; omega))
    rw [Steen.Action.clip_mem _ (by have := low i; omega)] at r
    exact r
  have ex : ∃ (a : Zone D) (f : Map (susp a.obj 32) (space l 80)),
      ∀ i, compute f (48+wt l i) (cls (gen (Model.degree l 80) i)) = u i := by
    have eq : Model.degree l 80 = fun i => 48+wt l i+32 := funext fun i => by unfold Model.degree; omega
    unfold space
    rw [eq]; exact realized H 32
  obtain ⟨a,f,hf⟩ := ex
  refine ⟨a,f,fun t e x hx => Steen.Map.same Steen.Cert.correct
    ((realize l 80).then (probe f 48)) q ?_ e hx⟩
  intro j g hg r
  obtain ⟨i,rfl,rfl⟩ := at_index hg
  change (probe f 48).lin (wt l i) ((realize l 80).lin (wt l i) (basis i.val)) = _
  rw [on_basis _ i r,probe_low _ (by have := low i; omega)]
  exact hf i

theorem start_kernel {f : Map (susp a.obj 32) (space l 80)}
    {q : Steen.Map (system l) (target D 48) 58}
    (h : ∀ t ≤ 58, ∀ x ∈ (system l).part t,
      (probe f 48).lin t ((realize l 80).lin t x) = q.lin t x)
    (r : Steen.Resolved 58 cs q.ker) : Steen.Resolved 58 cs (probe f 48).ker := by
  let p : Steen.Map q.ker (probe f 48).ker 58 := {
    lin := (realize l 80).lin
    send := by
      intro t x e hx
      rw [Steen.Map.mem_ker _ e] at hx ⊢
      exact ⟨(realize l 80).send e hx.1,(h t e x hx.1).trans hx.2⟩
    sq := by
      intro t i x e hx
      exact (realize l 80).sq e ((q.mem_ker (by omega)).mp hx).1 }
  refine r.transport Steen.Cert.correct p ?_ ?_
  · intro t e y hy
    rw [Steen.Map.mem_ker _ e] at hy
    obtain ⟨x,hx,rfl⟩ := Model.onto l (d := 80) (by decide) e y hy.1
    exact ⟨x,(q.mem_ker e).mpr ⟨hx,(h t e x hx).symm.trans hy.2⟩,rfl⟩
  intro t x e hx z
  exact Model.injective (d := 80) (by decide) e ((q.mem_ker e).mp hx).1 z

theorem gem_flex {ι : Type} {v : ι → ℕ} (h : ∀ i, 80 ≤ v i) : Flexible (Gem v) 33 := by
  apply Grid.flexible
  intro i
  have e := h i
  change Flexible (K (v i)) 33
  cases t : v i with
  | zero => omega
  | succ k => exact flexible_K (by omega)

theorem start (h : Test D) :
    ∃ A : State D 48, A.more [(1,41),(2,49),(3,57)] := by
  have r := h.resolved
  rw [Steen.bounds,Steen.Resolved] at r
  obtain ⟨l,hl,q,hq,k⟩ := r
  obtain ⟨a,f,hf⟩ := start_map hl q
  have onto : (probe f 48).Onto := by
    intro t e y hy
    obtain ⟨x,hx,rfl⟩ := hq e _ hy
    exact ⟨_,(realize l 80).send e hx,hf t e x hx⟩
  have e (i : Ix l) : 80 ≤ Model.degree l 80 i := Nat.le_add_right _ _
  have g := gem_flex e
  let s : Stages (space l 80) 32 48 :=
    g.stages (Grid.law (fun i => kLaw (Model.degree l 80 i))) (finite_gem _) (clean_gem _)
      (Attach.starts_gem e)
  exact ⟨⟨_,s,g,a,f,onto⟩,start_kernel hf k⟩

end Zone

end Barratt.Sym

end

/-! All homogeneous relations of the resolution transgress. Hence
pullback to the next stage kills the whole kernel in range. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


open Filter Set Topology
variable {D : Based}

namespace Zone
variable {a b c : Zone D}

open Model Steen.Free
variable {l : Steen.Frame} {t : ℕ} {u : Pack} {A : State D (d+1)}
  {b₁ : Attach A.S (Model.degree l (d+32))}
  {q₁ : Steen.Map (system l) (probe A.f (d+1)).ker 58}

structure Link (A : State D (d+1)) (l : Steen.Frame)
    (b : Attach A.S (Model.degree l (d+32))) (q : Steen.Map (system l) (probe A.f (d+1)).ker 58) :
    Prop where
  range : 46 ≤ d ∧ d ≤ 47
  low : ∀ i, 48 ≤ d+wt l i
  high : ∀ i, wt l i ≤ 49
  onto : q.Onto
  images : ∀ i, cls (b.rel i) = q.lin (wt l i) (basis i.val)

theorem link_exists (r : 46 ≤ d ∧ d ≤ 47) (low : ∀ i, 48 ≤ d+wt l i)
    (high : ∀ i, wt l i ≤ 49) (h : q₁.Onto) :
    ∃ b : Attach A.S (Model.degree l (d+32)), Link A l b q₁ := by
  have E (i : Ix l) : q₁.lin (wt l i) (basis i.val) ∈ group A.S (Model.degree l (d+32) i+1) := by
    have e : wt l i ≤ 58 := (high i).trans (by decide)
    have g := ((probe_ker e).mp (q₁.send e (member i e))).1
    rw [show Model.degree l (d+32) i+1=d+1+wt l i+32 by unfold Model.degree; omega]
    exact g
  have F (i : Ix l) : ∃ w, Cycle (Model.degree l (d+32) i+1) w ∧
      cls w = q₁.lin (wt l i) (basis i.val) := E i
  choose v hv ev using F
  exact ⟨⟨v,hv⟩,r,low,high,h,ev⟩

namespace Link
variable (h : Link A l b₁ q₁)

include h in
theorem lower (i : Ix l) : 80 ≤ Model.degree l (d+32) i := by
  have := h.low i; unfold Model.degree; omega

include h in
theorem upper (i : Ix l) : Model.degree l (d+32) i+1 < 2*80 := by
  have := h.high i; have := h.range; unfold Model.degree; omega

include h in
theorem word (i : Ix l) (w : List ℕ) (e : wt l i+w.sum ≤ 58) :
    Transfer b₁ (d+32+(wt l i+w.sum))
      (q₁.lin (wt l i+w.sum) ((system l).run (wt l i) w (basis i.val)))
      ((realize l (d+32)).lin (wt l i+w.sum) ((system l).run (wt l i) w (basis i.val))) := by
  induction w with
  | nil =>
    simp only [List.sum_nil,Nat.add_zero,Steen.Action.run_nil] at *
    rw [on_basis _ i e,← h.images]
    exact Transfer.gen_transfer b₁ i
  | cons j w ih =>
    rw [List.sum_cons] at e
    have g : wt l i ≤ 58 := by omega
    have u := Steen.Action.run_part (member i g) w
    rw [Steen.Action.run_cons,List.sum_cons,show wt l i+(j+w.sum)=wt l i+w.sum+j by omega,
      Steen.Map.sq _ (by omega) u,Steen.Map.sq _ (by omega) u]
    have E := (ih (by omega)).square (i := j) (by have := h.range; omega)
    rw [show d+32+(wt l i+w.sum)+1=d+1+32+(wt l i+w.sum) by omega] at E
    rw [← add_assoc (d+32)]
    exact E

include h in
theorem transfer (e : t ≤ 58) (hu : u ∈ (system l).part t) :
    Transfer b₁ (d+32+t) (q₁.lin t u) ((realize l (d+32)).lin t u) := by
  apply generate (P := fun x => Transfer b₁ (d+32+t) (q₁.lin t x)
    ((realize l (d+32)).lin t x)) (by omega) hu
  · rw [map_zero,map_zero]; exact Transfer.zero _ _
  · intro x y hx hy; rw [map_add,map_add]; exact hx.add hy
  intro j g hg w _ ew
  obtain ⟨i,rfl,rfl⟩ := at_index hg
  subst t
  exact h.word i w e

include h in
theorem kill {z : Classes A.S} (e : t ≤ 58) (hz : z ∈ (probe A.f (d+1)).ker.part t) :
    res b₁.proj z = 0 := by
  obtain ⟨x,hx,rfl⟩ := h.onto e _ hz
  exact (h.transfer e hx).kills

end Link

end Zone

end Barratt.Sym

end
