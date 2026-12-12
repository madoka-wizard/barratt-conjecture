import Barratt.Stable.Link
import Barratt.Sym.TwistComm

/-! No positive Steenrod square of degree at most 58 can hit
degree 104. Reduce the larger operations by the relation with
right factor of degree 32. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


open Filter Set Topology
variable {D : Based}

namespace Zone
variable {a b c : Zone D}

theorem lucas31 {a : ℕ} (e : a < 32) : Steen.oddBin 31 a = true := by
  have H : ∀ i : Fin 32, Steen.oddBin 31 i.val = true := by decide
  exact H ⟨a,e⟩

theorem Test.small (h : Test D) (p : 0 < i) (e : i ≤ 32) (s : n+i = 104)
    {x : W D} (hx : x ∈ part D n) : power D n i x = 0 := by
  by_cases r : i=1
  · subst i
    have a : n=103 := by omega
    subst n
    exact h.top _ hx
  rw [h.gap n (by omega) x hx,map_zero]

theorem Test.hit (h : Test D) (p : 0 < i) (e : i ≤ 58) (s : n+i = 104)
    {x : W D} (hx : x ∈ part D n) : power D n i x = 0 := by
  induction i using Nat.strong_induction_on generalizing n x with
  | h i ih =>
    by_cases v : i ≤ 32
    · exact h.small p v s hx
    let j := i-32
    have J : 0 < j ∧ j < 32 ∧ j+32=i := by unfold j; omega
    have E := (action D 0).relation (n := n) (x := x)
      (by change x ∈ part D (0+n); rwa [zero_add]) (a := j) (c := 32) (by omega)
    simp only [action,zero_add] at E
    rw [h.small (by omega) (by omega) (by omega) (power_raises hx 32),
      Finset.sum_eq_single 0] at E
    · simp only [Nat.sub_zero,mul_zero,Nat.add_zero,Nat.reduceSub,
        if_pos (lucas31 J.2.1),J.2.2] at E
      have g : power D n 0 x = x := (action D n).idSq (n := 0) hx
      rw [g] at E
      exact E.symm
    · intro t ht b
      rw [Finset.mem_range] at ht
      split
      · exact ih _ (by omega) (by omega) (by omega) (by omega) (power_raises hx t)
      rfl
    · intro z; exact (z (Finset.mem_range.mpr (by omega))).elim

end Zone

end Barratt.Sym

end

/-! The lifting obstruction of every relation vanishes in the
specified range of the input. -/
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

structure Raised (A : State D (d+1)) (b : Attach A.S (Model.degree l (d+32))) where
  a : Zone D
  f : Map (susp a.obj 32) b.total
  refines : a ≤ A.a
  square : f.then b.proj = (suspMap (inc refines) 32).then A.f

theorem Raised.nat (F : Raised A b₁) {z : Classes A.S} (h : z ∈ group A.S (n+32)) :
    compute F.f n (res b₁.proj z) = compute A.f n z := compute_nat F.refines F.square h

namespace Link
variable (h : Link A l b₁ q₁) (F : Raised A b₁)

include h in
theorem lift (v : Test D) : Nonempty (Raised A b₁) := by
  let r := fun i => d+1+wt l i
  have E (i : Ix l) : compute A.f (r i) (cls (b₁.rel i)) = 0 := by
    have e : wt l i ≤ 58 := (h.high i).trans (by decide)
    have g := (probe_ker e).mp (q₁.send e (member i e))
    rw [h.images]
    by_cases u : d+1+wt l i ≤ 57
    · exact g.2 u
    exact v.gap (d+1+wt l i) (by have := h.high i; have := h.range; omega) _ (compute_mem A.f g.1)
  obtain ⟨a,p,f,ef⟩ := join_lift A.f b₁ r (fun i => by unfold Model.degree r; omega)
    (fun i => by unfold r; omega) E
  exact ⟨⟨a,f,p,ef⟩⟩

include h in
theorem onto_lift (v : Test D) : (probe F.f d).Onto := by
  rw [probe_onto]
  intro t e u hu
  by_cases r : d+1 ≤ d+t
  · obtain ⟨w,hw,ew⟩ := A.source r e hu
    exact ⟨_,(hw.rest b₁.proj).mem,(F.nat hw.mem).trans ew⟩
  have z := v.gap _ (by have := h.range; omega) _ hu
  exact ⟨0,Submodule.zero_mem _,(map_zero _).trans z.symm⟩

include h in
theorem flex : Flexible b₁.total 33 :=
  b₁.flexible A.flex (by decide) (fun i => (by decide : 33 ≤ 80).trans (h.lower i))

include h in
theorem starts : Starts b₁.total 80 :=
  b₁.starts A.stage.clean A.stage.starts h.lower

def stages (h : Link A l b₁ q₁) : Stages b₁.total 32 48 :=
  let v := Classical.choice (b₁.twist_exists A.stage.law A.stage.clean A.stage.finite
    A.stage.starts h.upper)
  h.flex.stages v.law (b₁.finite A.stage.finite) (b₁.clean A.stage.clean) h.starts

def state (h : Link A l b₁ q₁) (F : Raised A b₁) (v : Test D) : State D d :=
  ⟨b₁.total,h.stages,h.flex,F.a,F.f,h.onto_lift F v⟩

def step (h : Link A l b₁ q₁) (F : Raised A b₁) (v : Test D) : Step A (h.state F v) where
  π := b₁.proj
  refines := F.refines
  square := F.square
  kill := by
    intro n e r z hz g
    have := h.range
    exact h.kill (t := n-(d+1)) (by omega)
      (probe_kernel hz (by omega) (by omega) g)

end Link

end Zone

end Barratt.Sym

end

/-! The projected kernel is detected on the fiber. Its image in the
fiber is the kernel of the free cover. -/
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

namespace Link
variable (h : Link A l b₁ q₁) (F : Raised A b₁)
  {z : Classes b₁.total}

include h in
theorem unique (e : t ≤ 58) (hz : z ∈ (probe F.f d).ker.part t)
    (w : res b₁.inc z = 0) : z = 0 := by
  obtain ⟨⟨y,hy,rfl⟩,gy⟩ := (probe_ker e).mp hz
  have := h.range
  by_cases r : d+t < 48
  · exact h.starts (by omega) hy
  obtain ⟨x,hx,ex⟩ := b₁.from_base A.stage.clean A.stage.starts h.lower hy w (by omega)
  rw [ex,← res_cls] at gy ⊢
  apply h.kill (t := (d+t)-(d+1)) (by omega)
  apply probe_kernel (n := d+t) hx.mem (by omega) (by omega)
  intro g
  exact (F.nat hx.mem).symm.trans (gy g)

include h in
theorem equal {w : Classes b₁.total} (e : t ≤ 58)
    (hz : z ∈ (probe F.f d).ker.part t) (hw : w ∈ (probe F.f d).ker.part t)
    (eq : res b₁.inc z = res b₁.inc w) : z = w := by
  apply rev_add.mp
  apply h.unique F e (Submodule.add_mem _ hz hw)
  rw [map_add,rev_add]; exact eq

include h in
theorem adjust (e : t ≤ 58) (hz : z ∈ group b₁.total (d+t+32)) :
    ∃ y ∈ (probe F.f d).ker.part t, res b₁.inc y = res b₁.inc z := by
  have := h.range
  by_cases r : d+t < 48
  · obtain ⟨u,hu,rfl⟩ := hz
    rw [h.starts (by omega) hu]
    exact ⟨0,Submodule.zero_mem _,rfl⟩
  by_cases l : d+t ≤ 57
  · obtain ⟨x,hx,ex⟩ := A.source (by omega : d+1 ≤ d+t) l (compute_mem F.f hz)
    refine ⟨z+res b₁.proj (cls x),(probe_ker e).mpr
      ⟨Submodule.add_mem _ hz (hx.rest _).mem,fun _ => ?_⟩,?_⟩
    · rw [map_add,F.nat hx.mem,ex]
      exact Steen.dup _
    rw [map_add,res_cls,res_cls,rest_rest,b₁.inc_proj,hx.red.zero_map,map_zero,add_zero]
  exact ⟨z,(probe_ker e).mpr ⟨hz,fun v => (l v).elim⟩,rfl⟩

include h in
theorem realize_ker (e : t ≤ 58) (hu : u ∈ q₁.ker.part t) :
    ∃ y ∈ (probe F.f d).ker.part t, res b₁.inc y = (realize l (d+32)).lin t u := by
  obtain ⟨r,z⟩ := (q₁.mem_ker e).mp hu
  have R := h.transfer e r
  rw [z] at R
  obtain ⟨v,hv,ev⟩ := R.cycle
  rw [show d+32+t=d+t+32 by omega] at hv
  obtain ⟨y,hy,ey⟩ := h.adjust F e hv.mem
  exact ⟨y,hy,ey.trans ev⟩

include h in
theorem restrict_ker (e : t ≤ 58) (hz : z ∈ (probe F.f d).ker.part t) :
    ∃ u ∈ q₁.ker.part t, res b₁.inc z = (realize l (d+32)).lin t u := by
  have := h.range
  have g := ((probe_ker e).mp hz).1
  rw [show d+t+32=d+32+t by omega] at g
  have y : res b₁.inc z ∈ (act l (d+32)).part t := by
    obtain ⟨x,hx,rfl⟩ := g; exact (hx.rest _).mem
  obtain ⟨x,hx,ex⟩ := Model.onto l (d := d+32) (by omega) e _ y
  have v := (h.transfer e hx).boundary A.stage.clean A.stage.starts h.lower
    (by omega) g ex.symm
  exact ⟨x,(q₁.mem_ker e).mpr ⟨hx,v⟩,ex.symm⟩

end Link

end Zone

end Barratt.Sym

end

/-! Transporting the remaining resolution to the new geometric
kernel, by the inverse of restriction to the fiber. -/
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

namespace Link
variable (h : Link A l b₁ q₁) (F : Raised A b₁)

include h in
theorem linear (t : ℕ) :
    ∃ p : Pack →ₗ[F₂] Classes b₁.total, t ≤ 58 → ∀ u ∈ q₁.ker.part t,
      p u ∈ (probe F.f d).ker.part t ∧ res b₁.inc (p u) = (realize l (d+32)).lin t u := by
  by_cases e : t ≤ 58
  · obtain ⟨p,hp⟩ := Steen.extend_graph (fun u z => u ∈ q₁.ker.part t ∧
        z ∈ (probe F.f d).ker.part t ∧ res b₁.inc z = (realize l (d+32)).lin t u)
      ⟨Submodule.zero_mem _,Submodule.zero_mem _,by rw [map_zero,map_zero]⟩ (by
        rintro x y u v ⟨hx,hu,eu⟩ ⟨hy,hv,ev⟩
        exact ⟨Submodule.add_mem _ hx hy,Submodule.add_mem _ hu hv,by rw [map_add,eu,ev,map_add]⟩)
      (by rintro u ⟨_,hu,eu⟩; exact h.unique F e hu (eu.trans (map_zero _)))
    refine ⟨p,fun _ u hu => ?_⟩
    obtain ⟨y,hy,ey⟩ := h.realize_ker F e hu
    rw [hp ⟨hu,hy,ey⟩]
    exact ⟨hy,ey⟩
  exact ⟨0,fun r => (e r).elim⟩

include h in
theorem resolve {cs : List (ℕ × ℕ)} (r : Steen.Resolved 58 cs q₁.ker) :
    Steen.Resolved 58 cs (probe F.f d).ker := by
  choose p hp using h.linear F
  have E : ∀ {t i x}, t+i ≤ 58 → x ∈ q₁.ker.part t →
      p (t+i) (q₁.ker.sq t i x) = (probe F.f d).ker.sq t i (p t x) := by
    intro t i x e hx
    have hu := hp t (by omega) x hx
    have hv := hp _ e _ (q₁.ker.raise hx i)
    apply h.equal F e hv.1 ((probe F.f d).ker.raise hu.1 i)
    rw [hv.2]
    have w := (realize l (d+32)).sq e ((q₁.mem_ker (by omega)).mp hx).1
    have H := (((probe F.f d).mem_ker (by omega)).mp hu.1).1
    change p t x ∈ group b₁.total (d+32+t) at H
    change (realize l (d+32)).lin _ ((system l).sq t i x) =
      res b₁.inc (Steen.Space.op _ (d+32+t) i (p t x))
    rw [Q.op_nat _ H,hu.2]
    exact w
  let f : Steen.Map q₁.ker (probe F.f d).ker 58 := {
    lin := p
    send := fun {t x} e hx => (hp t e x hx).1
    sq := E }
  refine r.transport Steen.Cert.correct f ?_ ?_
  · intro t e y hy
    obtain ⟨u,hu,eu⟩ := h.restrict_ker F e hy
    exact ⟨u,hu,h.equal F e (hp t e u hu).1 hy ((hp t e u hu).2.trans eu.symm)⟩
  intro t x e hx z
  have := h.range
  apply Model.injective (d := d+32) (by omega) e ((q₁.mem_ker e).mp hx).1
  change p t x = 0 at z
  rw [← (hp t e x hx).2,z,map_zero]

end Link

theorem next_stage {cs : List (ℕ × ℕ)} (v : Test D) (A : State D (d+1))
    (r : 46 ≤ d ∧ d ≤ 47) (w : 48 ≤ d+n) (e : m ≤ 49)
    (R : A.more ((n,m)::cs)) : ∃ B : State D d, Nonempty (Step A B) ∧ B.more cs := by
  rw [State.more,Steen.Resolved] at R
  obtain ⟨l,hl,q,hq,k⟩ := R
  obtain ⟨b,h⟩ := link_exists (q₁ := q) r (fun i => by have := weight hl i; omega)
    (fun i => (weight hl i).2.trans e) hq
  obtain ⟨F⟩ := h.lift v
  exact ⟨h.state F v,⟨h.step F v⟩,h.resolve F k⟩

end Zone

end Barratt.Sym

end

/-! The two attachments suffice. At the final relative degree
every word on a generator of the remaining cover has positive weight. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


open Filter Set Topology
variable {D : Based}

namespace Zone
variable {a b c : Zone D}

open Model Steen.Free

theorem Test.last {l : Steen.Frame} (h : Test D) (b : Steen.Between (3,57) l)
    (p : Steen.Map (system l) (action D 46) 58) {u : Pack} (hu : u ∈ (system l).part 58) :
    p.lin 58 u = 0 := by
  apply generate (P := fun x => p.lin 58 x = 0) (by decide) hu
  · rw [map_zero]
  · intro x y hx hy; rw [map_add,hx,hy,zero_add]
  intro j g hg w hw ew
  obtain ⟨i,rfl,rfl⟩ := at_index hg
  have r : (l.get i).1 ≤ 57 := (weight b i).2
  cases w with
  | nil => simp only [List.sum_nil] at ew; omega
  | cons a w =>
    rw [Index.Valid] at hw
    rw [List.sum_cons] at ew
    have e : (l.get i).1+w.sum+a=58 := by omega
    have G := Steen.Action.run_part (basis_mem Steen.Cert.correct (index i) (by omega)) w
    have E := p.sq (a := a) (by omega) G
    rw [e] at E
    rw [Steen.Action.run_cons,E]
    exact h.hit hw.1 (by omega) (by omega : 46+((l.get i).1+w.sum)+a=104)
      (p.send (by omega) G)

theorem State.finish (v : Test D) (A : State D 46) (h : A.more [(3,57)])
    {z : Classes A.S} (hz : z ∈ group A.S 136) : compute A.f 104 z = 0 := by
  rw [State.more,Steen.Resolved] at h
  obtain ⟨l,b,q,hq,_⟩ := h
  let p : Steen.Map (probe A.f 46).ker (action D 46) 58 := {
    lin := (evaluate A.f 46 58).lin
    send := fun {t x} e hx => (evaluate A.f 46 58).send e (((probe A.f 46).mem_ker e).mp hx).1
    sq := fun {t i x} e hx => (evaluate A.f 46 58).sq e
      (((probe A.f 46).mem_ker (by omega)).mp hx).1 }
  have g : z ∈ (probe A.f 46).ker.part 58 :=
    (probe_ker (by decide)).mpr ⟨hz,fun t => (by omega)⟩
  obtain ⟨u,hu,rfl⟩ := hq (by decide : 58 ≤ 58) z g
  exact v.last b (q.then p) hu

structure Tower (D : Based) where
  start : State D 48
  mid : State D 47
  last : State D 46
  one : Step start mid
  two : Step mid last
  vanish : ∀ z ∈ group last.S 136, compute last.f 104 z = 0

theorem Test.tower (v : Test D) : Nonempty (Tower D) := by
  obtain ⟨A,hA⟩ := start v
  obtain ⟨B,⟨p⟩,hB⟩ := next_stage (d := 47) (n := 1) (m := 41) v A
    (by decide) (by decide) (by decide) hA
  obtain ⟨C,⟨q⟩,hC⟩ := next_stage (d := 46) (n := 2) (m := 49) v B
    (by decide) (by decide) (by decide) hB
  exact ⟨⟨A,B,C,p,q,fun _ hz => C.finish v hC hz⟩⟩

end Zone

end Barratt.Sym

end
