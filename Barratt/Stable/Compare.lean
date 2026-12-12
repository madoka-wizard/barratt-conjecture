import Mathlib.LinearAlgebra.Projection
import Barratt.Stable.Finish
import Barratt.Sym.Theta.Product

/-! Locally zero classes on the cone form a subspace invariant
under squares. The connecting homomorphism detects the remaining
bottom class modulo evaluation of upper classes. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


open Filter Set Topology
variable {D : Based}

namespace Zone
variable {a b c : Zone D}

open Steen.Space
variable {f : Map (susp a.obj k) S}
  {z : Classes (Cof.obj f)}

theorem gone_of {g : Map (susp b.obj k) S} (e : b ≤ a)
    (h : g.then (ident S) = (suspMap (inc e) k).then f)
    (v : res (Cof.induced h) z = 0) : Gone f z := by
  have E : g = thin f e := h
  subst g
  exact ⟨b,e,v⟩

theorem descend (e : b ≤ a) (h : Gone (thin f e) (res (shrink f e) z)) : Gone f z := by
  obtain ⟨c,u,v⟩ := h
  have E : (thin (thin f e) u).then (ident S) = (suspMap (inc (u.trans e)) k).then f :=
    (shrink_same f e u).symm
  apply gone_of (u.trans e) E
  rw [Cof.compose_induced (thin_sq (thin f e) u) (thin_sq f e) E (susp_comp (inc u) (inc e) k) rfl,
    ← compose_res]
  exact v

theorem Gone.sq (h : Gone f z) (hz : z ∈ group (Cof.obj f) n) (i : ℕ) :
    Gone f (op (Cof.obj f) n i z) := by
  obtain ⟨b,e,g⟩ := h
  exact ⟨b,e,by rw [Q.op_nat _ hz,g,map_zero]⟩

def goneSub (f : Map (susp a.obj k) S) : Submodule F₂ (Classes (Cof.obj f)) where
  carrier := {x | Gone f x}
  zero_mem' := ⟨a,le_rfl,map_zero _⟩
  add_mem' := fun hx hy => Gone.add hx hy
  smul_mem' := by
    rintro t x ⟨b,e,h⟩
    exact ⟨b,e,by rw [map_smul,h,smul_zero]⟩

theorem detect (f : Map (susp a.obj k) S) :
    ∃ F : Classes (Cof.obj f) →ₗ[F₂] Classes (Cof.obj f),
      ∀ z, F z = 0 ↔ Gone f z := by
  obtain ⟨B,h⟩ := (goneSub f).exists_isCompl
  refine ⟨B.projection (goneSub f) h.symm,fun x => ?_⟩
  rw [← LinearMap.mem_ker,Submodule.ker_projection]; rfl

theorem gone_delta (f : Map (susp a.obj k) S) (p : 0 < r)
    {x : Classes a.obj} (h : x ∈ group a.obj r) (e : a.read x = 0) :
    Gone f (Cof.delta f r x) := by
  obtain ⟨b,g,v⟩ := read_zero e
  exact ⟨b,g,by rw [shrink,Cof.delta_nat (thin_sq f g) p h,v,map_zero]⟩

theorem Test.gone_gap (v : Test D) (l : 57 < r) (u : r ≤ 102)
    (h : z ∈ group (Cof.obj f) (r+k+1)) (e : res (Cof.base f) z = 0) : Gone f z := by
  obtain ⟨w,hw,rfl⟩ := Cof.exact_at (by omega : 0 < r) h e
  exact gone_delta f (by omega) hw.mem (v.gap _ (by omega) _ (read_mem hw.mem))

theorem Test.gone_top (v : Test D) (h : z ∈ group (Cof.obj f) (103+k+1))
    (e : res (Cof.base f) z = 0) : Gone f (op _ (103+k+1) 1 z) := by
  obtain ⟨w,hw,rfl⟩ := Cof.exact_at (by decide : 0 < 103) h e
  rw [Cof.delta_sq f (by decide) hw]
  apply gone_delta f (by decide) (hw.square 1).mem
  rw [← op_cycle hw,← power_read hw.mem]
  exact v.top _ (read_mem hw.mem)

theorem read_delta (f : Map (susp a.obj k) S) (p : 0 < r) {x : Op a.obj} (h : Cycle r x)
    (g : Gone f (Cof.delta f r (cls x))) :
    ∃ z ∈ group S (r+k), a.read (cls x) = compute f r z := by
  obtain ⟨b,e,v⟩ := g
  rw [shrink,Cof.delta_nat (thin_sq f e) p h.mem,res_cls,Cof.delta_exact _ p (h.rest _)] at v
  obtain ⟨w,hw,ew⟩ := v
  refine ⟨_,hw.mem,?_⟩
  rw [← read_inc e,res_cls,ew,compute_cls f hw,Cof.pull,thin,← rest_rest,des_map,
    ← res_cls,read_inc]
  rfl

end Zone

end Barratt.Sym

end

/-! Mapping cones compared over a fixed lower row. The same
commuting squares hold on every finer neighborhood. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


open Filter Set Topology
variable {D : Based}

namespace Zone
variable {a b c : Zone D}

variable {f : Map (susp a.obj k) S} {p : Map S T}

def pin (f : Map (susp a.obj k) S) (p : Map S T) :=
  Cof.induced (show f.then p = (ident _).then (f.then p) from rfl)

theorem pin_base (f : Map (susp a.obj k) S) (p : Map S T)
    (z : Classes (Cof.obj (f.then p))) :
    res (Cof.base f) (res (pin f p) z) = res p (res (Cof.base (f.then p)) z) := by
  rw [compose_res,compose_res]; rfl

theorem pin_shrink (f : Map (susp a.obj k) S) (p : Map S T) (e : b ≤ a) :
    (shrink f e).then (pin f p) = (pin (thin f e) p).then (shrink (f.then p) e) := by
  have E : (thin f e).then p = (suspMap (inc e) k).then (f.then p) := rfl
  have L := Cof.compose_induced (thin_sq f e)
    (show f.then p = (ident _).then (f.then p) from rfl) E rfl rfl
  have R := Cof.compose_induced
    (show (thin f e).then p = (ident _).then ((thin f e).then p) from rfl)
    (thin_sq (f.then p) e) E rfl rfl
  exact L.symm.trans R

structure Root (f : Map (susp a.obj k) S) where
  low : Map a.obj (loops S k)
  square : f.then (ident S) = (suspMap low k).then (epsilon S k)

theorem root_exists (f : Map (susp a.obj k) S) : Nonempty (Root f) := by
  obtain ⟨u,e⟩ := factor a.clean k f
  exact ⟨⟨u,e.symm⟩⟩

namespace Root
variable (R : Root f)

def cone (R : Root f) : Map (Cof.obj f) (Q.space S k) := Cof.induced R.square

theorem base (R : Root f) (z : Classes (Q.space S k)) :
    res (Cof.base f) (res R.cone z) = Q.proj S k z := by
  rw [compose_res]; rfl

def over (R : Root f) (p : Map S T) : Root (f.then p) where
  low := R.low.then (within p k)
  square := by
    have H : f = (suspMap R.low k).then (epsilon S k) := R.square
    change f.then p = _
    conv_lhs => rw [H,Grid.comp,epsilon_nat]
    rw [susp_comp]; rfl

theorem comp (R : Root f) (p : Map S T) :
    R.cone.then (Q.induced k p) = (pin f p).then (R.over p).cone := by
  have e : f.then p = (suspMap (R.low.then (within p k)) k).then (epsilon T k) :=
    (R.over p).square
  have L := Cof.compose_induced R.square (epsilon_nat p k) e (susp_comp _ _ _) rfl
  have V := Cof.compose_induced (show f.then p = (ident _).then (f.then p) from rfl)
    (R.over p).square e rfl rfl
  exact L.symm.trans V

theorem down (R : Root f) (e : 0 < r) {x : Classes (loops S k)}
    (h : x ∈ group (loops S k) r) :
    res R.cone (Q.down S k r x) = Cof.delta f r (res R.low x) :=
  Cof.delta_nat R.square e h

theorem pull (R : Root f) (x : Op S) : rest R.low (slope k x) = Cof.pull f x := by
  have E : f = (suspMap R.low k).then (epsilon S k) := R.square
  conv_rhs => rw [Cof.pull,E,← rest_rest,des_map]
  rfl

end Root

end Zone

end Barratt.Sym

end

/-! The first step factors through the two-relation universal
space. The second step removes the remaining low ambiguity. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


open Filter Set Topology
variable {D : Based}

namespace Zone
variable {a b c : Zone D}

open Steen.Space
open Theta Theta.StageOne
variable {P : Tower D} {x : W D}

structure Choice (P : Tower D) (x : W D) where
  g : Map P.mid.S attach.total
  read : compute P.mid.f 48 (cls (rest g StageOne.upper)) = x
  one : cls (square 80 1 (rest g StageOne.upper)) = 0
  input : cls (rest g (Cof.fst data.val)) = 0

theorem Tower.choose (P : Tower D) (h : x ∈ part D 48)
    (a : power D 48 1 x = 0) (b : power D 48 2 x = 0) : Nonempty (Choice P x) := by
  obtain ⟨w,hw,ew⟩ := P.start.source (by decide : 48 ≤ 48) (by decide) h
  have E (i : ℕ) (e : i ≤ 57) (g : power D 48 i x = 0) :
      cls (rest P.one.π (square 80 i w)) = 0 := by
    have H : cls (square 80 i w) ∈ group P.start.S (48+i+32) := by
      rw [show 48+i+32=80+i by omega]; exact (hw.square i).mem
    apply P.one.kill (n := 48+i) (by omega) (by omega) _ H
    intro _
    rw [← op_cycle hw,compute_sq _ hw.mem,ew,g]
  have s1 := E 1 (by decide) a
  have s2 := E 2 (by decide) b
  have U (i : Bool) : cls (rest (P.one.π.then (classify hw)) (attach.rel i)) = 0 := by
    rw [← rest_rest]
    cases i
    · change cls (rest _ (rest _ (square 80 2 (fund 80)))) = _
      rw [rest_square,classify_fund]; exact s2
    change cls (rest _ (rest _ (square 81 2 (square 80 1 (fund 80))))) = _
    rw [rest_square,rest_square (classify hw) 80,classify_fund,rest_square,
      ← op_cycle ((hw.square 1).rest P.one.π),s1,map_zero]
  obtain ⟨g,eg⟩ := attach.lifts _ U
  have eq : rest g StageOne.upper = rest P.one.π w := by
    rw [StageOne.upper,rest_rest,eg,← rest_rest,classify_fund]
  refine ⟨⟨g,?_,?_,?_⟩⟩
  · rw [eq,← res_cls,P.one.nat hw.mem,ew]
  · rw [eq,← rest_square,s1]
  rw [data_eq,input_fst,rest_square]
  change cls (square 80 50 (rest g StageOne.upper)) = 0
  rw [eq,← rest_square,← res_cls]
  exact P.one.kill (n := 98) (by decide) (by decide) _ (hw.square 50).mem (by omega)

theorem slope_null {u : Op S} (h : Reduced u) (e : cls u = 0) (k : ℕ) :
    cls (slope k u) = 0 := by
  rw [slope_congr h (Reduced.zero _) (e.trans (map_zero _).symm) k,slope_zero,map_zero]

namespace Choice
variable (c : Choice P x)

def map (c : Choice P x) := P.two.π.then c.g

theorem high (c : Choice P x) : compute P.last.f 48 (cls (rest c.map StageOne.upper)) = x := by
  rw [map,← rest_rest,← res_cls,P.two.nat (n := 48) (upper_cycle.rest c.g).mem,c.read]

theorem low49 (c : Choice P x) : cls (rest (within c.map 32) (square 48 1 StageOne.bottom)) = 0 := by
  rw [StageOne.bottom,← slope_square (k := 32) (n := 48) upper_cycle.dim upper_cycle.red,
    ← slope_rest,map,← rest_rest]
  apply slope_null (((upper_cycle.square 1).red.rest c.g).rest P.two.π)
  rw [rest_square c.g,← res_cls,c.one,map_zero]

theorem gap (c : Choice P x) (v : Test D) : Gap (within c.map 32) := by
  intro n hn u hu
  by_cases e : n=49
  · subst n
    rcases first49 hu with w|w
    · rw [← res_cls,w,map_zero]
    rw [← res_cls,w,res_cls]; exact c.low49
  unfold Hole at hn
  obtain ⟨z,hz,ez⟩ := stages.surj hu (by omega)
  rw [← res_cls,ez,res_cls,← slope_rest,map,← rest_rest]
  apply slope_null ((hz.red.rest c.g).rest P.two.π)
  rw [← res_cls]
  apply P.two.kill (n := n) (by omega) (by omega) _ (hz.rest _).mem
  intro _
  exact v.gap n (by omega) _ (compute_mem _ (hz.rest _).mem)

end Choice

end Zone

end Barratt.Sym

end

/-! Primary indeterminacy disappears in the mapping cone after
one transition. This applies to the secondary operation once its
input vanishes on the previous stage. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


open Filter Set Topology
variable {D : Based}

namespace Zone
variable {a b c : Zone D}

open Steen.Space
variable {f : Map (susp a.obj 32) S} {p : Map S T}

def Clears (p : Map S T) :=
  ∀ n, 90 ≤ n → n ≤ 105 → ∀ z ∈ group T (n+32), res p z = 0

theorem Step.clears {A : State D (d+1)} {B : State D d} (e : Step A B) : Clears e.π :=
  fun _ l r z h => e.kill (by omega) r z h (by omega)

theorem Clears.base (e : Clears p) (l : 90 ≤ n) (r : n ≤ 105)
    {z : Classes (Cof.obj (f.then p))} (h : z ∈ group (Cof.obj (f.then p)) (n+32)) :
    res (Cof.base f) (res (pin f p) z) = 0 := by
  rw [pin_base]
  exact e n l r _ (res_group _ h)

theorem Clears.gone (e : Clears p) (v : Test D) (l : 89 ≤ r) (u : r ≤ 102)
    {z : Classes (Cof.obj (f.then p))} (h : z ∈ group (Cof.obj (f.then p)) (r+32+1)) :
    Gone f (res (pin f p) z) := by
  apply v.gone_gap (r := r) (by omega) u (res_group _ h)
  rw [show r+32+1=r+1+32 by omega] at h
  exact e.base (n := r+1) (by omega) (by omega) h

theorem Clears.primary (e : Clears p) (v : Test D) (l : 89 ≤ r) (u : r ≤ 102)
    {z : Classes (Cof.obj (f.then p))} (h : z ∈ group (Cof.obj (f.then p)) (r+32+1)) (i : ℕ) :
    Gone f (res (pin f p) (op _ (r+32+1) i z)) := by
  rw [Q.op_nat _ h]
  exact (e.gone v l u h).sq (res_group _ h) i

theorem Clears.theta_null (e : Clears p) (v : Test D) (t : Theta.Data (Cof.obj (f.then p)))
    (h : cls t.val = 0) : Gone f (res (pin f p) (cls t.theta)) := by
  obtain ⟨x,y,z,hx,hy,hz,g⟩ := t.exact_input h
  rw [g,map_add,map_add]
  exact ((e.primary v (r := 100) (by decide) (by decide) hx.mem 4).add
    (e.primary v (r := 101) (by decide) (by decide) hy.mem 3)).add
    (e.primary v (r := 102) (by decide) (by decide) hz.mem 2)


theorem pin_theta {f : Map (susp a.obj k) S}
    (t : Theta.Data (Cof.obj (f.then p))) (h : Gone (f.then p) (cls t.val))
    (r : ∀ (b : Zone D) (g : Map (susp b.obj k) S) (y : Theta.Data (Cof.obj (g.then p))),
      cls y.val = 0 → Gone g (res (pin g p) (cls y.theta))) :
    Gone f (res (pin f p) (cls t.theta)) := by
  obtain ⟨b,i,hi⟩ := h
  apply descend i
  rw [compose_res,pin_shrink,← compose_res,res_cls,t.theta_nat]
  exact r b (thin f i) (t.pre (shrink (f.then p) i)) hi

theorem Clears.theta (e : Clears p) (v : Test D) (t : Theta.Data (Cof.obj (f.then p)))
    (h : Gone (f.then p) (cls t.val)) : Gone f (res (pin f p) (cls t.theta)) :=
  pin_theta t h (fun _ g y => e.theta_null (f := g) v y)

end Zone

end Barratt.Sym

end

/-! All four error terms of the secondary calculation vanish under
the map from the last cone, after passing to germs. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


open Filter Set Topology
variable {D : Based}

namespace Zone
variable {a b c : Zone D}

open Steen.Space
open Theta Theta.StageOne
variable {P : Tower D} {x : W D}

theorem first_projection (g : Map S T) (k : ℕ) (u : Op (Q.space T k)) :
    Q.proj S k (cls (rest (Q.induced k g) u)) = cls (rest g (Cof.fst u)) := rfl

namespace Choice
variable (c : Choice P x) (R : Root P.last.f)

def midCone (c : Choice P x) (R : Root P.last.f) :
    Map (Cof.obj (P.last.f.then P.two.π)) (Q.space attach.total 32) :=
  (R.over P.two.π).cone.then (Q.induced 32 c.g)

def lastCone (c : Choice P x) (R : Root P.last.f) :
    Map (Cof.obj P.last.f) (Q.space attach.total 32) :=
  R.cone.then (Q.induced 32 c.map)

theorem split_cone (c : Choice P x) (R : Root P.last.f) :
    c.lastCone R = (pin P.last.f P.two.π).then (c.midCone R) := by
  rw [lastCone,map,Q.induced_comp,← Grid.comp,R.comp]; rfl

theorem first_null (c : Choice P x) (R : Root P.last.f) (v : Test D) :
    Gone (P.last.f.then P.two.π) (cls (rest (c.midCone R) data.val)) := by
  apply v.gone_gap (r := 97) (by decide) (by decide) (data.cycle.rest _).mem
  rw [midCone,← rest_rest,← res_cls,(R.over P.two.π).base,first_projection,c.input]

theorem theta (c : Choice P x) (R : Root P.last.f) (v : Test D) :
    Gone P.last.f (res (c.lastCone R) (cls data.theta)) := by
  rw [c.split_cone,← compose_res,res_cls,data.theta_nat]
  exact P.two.clears.theta v (data.pre (c.midCone R)) (c.first_null R v)

theorem primary (c : Choice P x) (R : Root P.last.f) (v : Test D)
    (l : 89 ≤ r) (u : r ≤ 102)
    {z : Classes (Q.space attach.total 32)} (h : z ∈ group (Q.space attach.total 32) (r+32+1))
    (i : ℕ) : Gone P.last.f (res (c.lastCone R) (op _ (r+32+1) i z)) := by
  rw [c.split_cone,← compose_res,Q.op_nat _ h]
  exact P.two.clears.primary v l u (res_group (c.midCone R) h) i

theorem ninth (c : Choice P x) (R : Root P.last.f) (v : Test D) :
    Gone P.last.f (res (c.lastCone R) (Q.beta 32 48 9 StageOne.upper)) := by
  have E : Q.beta 32 48 8 StageOne.upper ∈ group (Q.space attach.total 32) 136 :=
    Q.beta_mem (k := 32) (p := 48) (r := 103) (by decide) (by decide : 0 < 8)
      (by decide) upper_cycle
  rw [← Q.sq1_beta8 upper_cycle,Q.op_nat _ E]
  apply v.gone_top (res_group (c.lastCone R) E)
  rw [c.split_cone,← compose_res]
  exact P.two.clears.base (n := 104) (by decide) (by decide) (res_group (c.midCone R) E)

theorem product (c : Choice P x) (R : Root P.last.f) (v : Test D) :
    Gone P.last.f (res (c.lastCone R) (Q.down attach.total 32 104
      (cls (mult 0 StageOne.bottom (square 48 8 StageOne.bottom))))) := by
  obtain ⟨F,hF⟩ := detect P.last.f
  let L := F.comp (res R.cone)
  have E (z : Classes (Q.space attach.total 32)) :
      L (Q.act 32 c.map z) = 0 ↔ Gone P.last.f (res (c.lastCone R) z) := by
    rw [lastCone,← compose_res]; exact hF _
  apply (E _).mp
  apply product_zero P.last.stage c.map (c.gap v) L
  · exact (E _).mpr (c.ninth R v)
  · intro z hz
    exact (E _).mpr (c.primary R v (r := 100) (by decide) (by decide) hz 4)
  · exact (E _).mpr (c.primary R v (r := 96) (by decide) (by decide)
      (Q.beta_mem (p := 48) (r := 96) (k := 32) (by decide) (by decide : 0 < 1)
        (by decide) upper_cycle) 8)
  exact (E _).mpr (c.theta R v)

end Choice

end Zone

end Barratt.Sym

end
