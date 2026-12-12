import Barratt.Sym.Mixed.Diagonal

/-! Every symmetric mixed class in the quadratic range is a
polarization. The diagonal is supplied by the first excess square. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Q
open Steen.Space
variable {u v w : Op S} {x y : Op (loops S k)}

variable {z : Op (prod (loops S k) (loops S k))}

theorem polar_surj (a : Stages S k d) (_pd : 0 < d) (pk : 0 < k)
    (pr : 0 < r) (l : r < 3*d) (h : Trim r z) (e : cls z = cls (rest (swap _ _) z)) :
    ∃ t, t ∈ group (space S k) (r+k+1) ∧ polar k a.law t = bridge S S k r (cls z) := by
  let P (c : Classes (prod (loops S k) (loops S k))) :=
    ∃ t, t ∈ group (space S k) (r+k+1) ∧ polar k a.law t = bridge S S k r c
  refine Trim.generate_fixed (P := P) a.bottom.clean a.bottom.finite a.bottom.starts h e
    ⟨0,(group _ _).zero_mem,by rw [map_zero,map_zero]⟩ ?_ ?_ ?_
  · rintro _ _ ⟨t,mt,et⟩ ⟨w,mw,ew⟩
    exact ⟨t+w,(group _ _).add_mem mt mw,by rw [map_add,map_add,et,ew]⟩
  · intro p hp ep x hx
    obtain ⟨u,hu,eu⟩ := a.surj hx (by omega)
    have C := a.law.cop_low a.clean a.finite a.starts hu (by omega)
    refine ⟨beta k p 1 u,beta_mem (by omega) (by decide) (by omega) hu,?_⟩
    rw [polar_one (by omega) pk hu C,show 2*p = r by omega,
      Cycle.change_cross a.bottom.clean a.bottom.clean hx hu.slope hx hu.slope eu eu]
    rfl
  · intro p q hp hq ep x y hx hy
    refine ⟨down S k r (cls (mult 0 x y)),down_mem pr (show Cycle r (mult 0 x y) from
      ep ▸ hx.prod hy),?_⟩
    rw [polar_product a pr hx hy ep (by omega) (by omega),map_add,map_add]; rfl

end Q

end Barratt.Sym

end

/-! Naturality of the polarization in the quadratic range. No
compatibility with the chosen binary laws is required of the map. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Q
open Steen.Space
variable {u v w : Op S} {x y : Op (loops S k)}

def twice (f : Map T S) := ((left T T).then f).pair ((right T T).then f)

theorem twice_cross (f : Map T S) (u v : Op S) :
    rest (twice f) (cross u v) = cross (rest f u) (rest f v) := by
  rw [cross,cross,rest_mult]; rfl

theorem twice_together (f : Map T S) (k : ℕ) :
    (within (twice f) k).then (together S S k) =
      (together T T k).then (twice (within f k)) := by
  change ((within (twice f) k).then (within (left S S) k)).pair
    ((within (twice f) k).then (within (right S S) k)) = _
  rw [← within_comp,← within_comp]
  change (within ((left T T).then f) k).pair (within ((right T T).then f) k) = _
  rw [within_comp,within_comp]; rfl

theorem bridge_nat (f : Map T S) (pr : 0 < r)
    {z : Op (prod (loops S k) (loops S k))} (h : Cycle r z) :
    act k (twice f) (bridge S S k r (cls z)) =
      bridge T T k r (cls (rest (twice (within f k)) z)) := by
  rw [bridge_eq,act_down _ pr (h.rest _).mem,res_cls,rest_rest,twice_together,
    bridge_eq,rest_rest]

theorem tensor_nat (f : Map T S) (pr : 0 < r)
    (h : Cycle p x) (g : Cycle q y) (e : p+q=r) :
    act k (twice f) (tensor S k r x y) =
      tensor T k r (rest (within f k) x) (rest (within f k) y) := by
  subst r
  have E := bridge_nat f pr (h.cross g)
  rw [twice_cross] at E
  exact E

theorem polar_act (a : Stages S k d) (c : Stages T k d) (pd : 0 < d) (pk : 0 < k)
    (pr : 0 < r) (l : r < 3*d) (j : r+1 < 2*d+k) (f : Map T S)
    {z : Classes (space S k)} (h : z ∈ group (space S k) (r+k+1)) :
    polar k c.law (act k f z) = act k (twice f) (polar k a.law z) := by
  refine generate_simple (P := fun z => polar k c.law (act k f z) =
    act k (twice f) (polar k a.law z)) a pd pk pr l j h ?_ ?_ ?_ ?_
  · simp only [map_zero]
  · intro x y g e
    rw [map_add,map_add,map_add,map_add,g,e]
  · intro p q hp hq ep x y hx hy
    subst r
    rw [act_down _ pr (hx.prod hy).mem,res_cls,rest_mult,polar_product a pr hx hy rfl
        (by omega) (by omega),polar_product c pr (hx.rest _) (hy.rest _) rfl (by omega) (by omega),
      map_add,tensor_nat _ pr hx hy rfl,tensor_nat _ pr hy hx (by omega)]
  · intro p i hp hi hk ep u hu
    rw [act_beta _ (by omega : 0 < p) hi hu]
    have A := a.law.cop_low a.clean a.finite a.starts hu (by omega)
    have C := c.law.cop_low c.clean c.finite c.starts (hu.rest f) (by omega)
    by_cases q : i=1
    · subst i
      rw [polar_one (by omega) pk hu A,polar_one (by omega) pk (hu.rest f) C,slope_rest]
      exact (tensor_nat f (by omega : 0 < 2*p) hu.slope hu.slope (by omega)).symm
    · rw [polar_beta (by omega) (by omega : 1 < i) hk hu A,
        polar_beta (by omega) (by omega : 1 < i) hk (hu.rest f) C,map_zero]

end Q

end Barratt.Sym

end

/-! Separating linear combinations of products and first excess squares
from the part which is invisible to polarization. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Q
open Steen.Space
variable {u v w : Op S} {x y : Op (loops S k)}

variable {z z' : Classes (space S k)}

def Pure (d p : ℕ) (z : Classes (space S k)) :=
  ∃ (y : Op (loops S k)) (u : Op S), Ordered (loops S k) d (2*p) y ∧
    Cycle (p+k) u ∧ z = down S k (2*p) (cls y) + beta k p 1 u

theorem Pure.product (pd : 0 < d) (hp : d ≤ p) (h : Ordered (loops S k) d (2*p) x) :
    Pure d p (down S k (2*p) (cls x)) :=
  ⟨_,0,h,Cycle.zero _ _,by rw [beta_zero _ _ (by omega : 0 < p) (by decide : 0 < 1),add_zero]⟩

theorem Pure.zero (S : Obj) (k : ℕ) (pd : 0 < d) (hp : d ≤ p) :
    Pure d p (0 : Classes (space S k)) := by
  have E := Pure.product (S := S) (k := k) pd hp ((Ordered.closed ..).zero)
  rwa [map_zero,map_zero] at E

theorem Pure.first (d : ℕ) (h : Cycle (p+k) u) : Pure d p (Q.beta k p 1 u) :=
  ⟨0,u,(Ordered.closed ..).zero,h,by rw [map_zero,map_zero,zero_add]⟩

theorem Pure.add (pd : 0 < d) (hp : d ≤ p) (pk : 0 < k) (h : Pure d p z)
    (g : Pure d p z') : Pure d p (z+z') := by
  obtain ⟨x,u,hx,hu,rfl⟩ := h
  obtain ⟨y,v,hy,hv,rfl⟩ := g
  have H := Ordered.prod hu.slope hv.slope hp hp (by omega : p+p=2*p)
  refine ⟨x+y+_,u+v,(Ordered.closed ..).add ((Ordered.closed ..).add hx hy) H,hu.add hv,?_⟩
  rw [map_add,map_add,map_add,map_add,← beta_one (by omega : 0 < p) pk hu hv]
  rw [add_add_add_comm (down S k (2*p) (cls x)) (beta k p 1 u),
    add_assoc (down S k (2*p) (cls x) + _),add_right_comm (beta k p 1 (u+v)),
    add_self,zero_add]

theorem Pure.detect (a : Stages S k d) (pd : 0 < d) (hp : d ≤ p) (pk : 0 < k)
    (l : 2*p < 3*d) (j : 2*p+k < 2*(d+k)) (h : Pure d p z)
    (e : polar k a.law z = 0) : z = 0 := by
  obtain ⟨y,u,hy,hu,rfl⟩ := h
  have C := a.law.cop_low a.clean a.finite a.starts hu (by omega)
  have hc := Trim.cop a.bottom.law hy.cycle
  have hx : Trim (2*p) (cross (slope k u) (slope k u)) := by
    rw [Nat.two_mul]; exact Trim.cross hu.slope hu.slope
  have pr : 0 < 2*p := by omega
  rw [map_add,polar_down a pr hy.cycle,polar_one (by omega : 0 < p) pk hu C] at e
  have B := bridge_detect a a pr (by omega) (hc.add hx) (by
    rw [map_add,map_add,bridge_eq,bridge_eq]; exact e)
  rw [map_add] at B
  have X := Ordered.diagonal_zero a.bottom.clean a.bottom.finite a.bottom.starts a.bottom.law
    l hy hu.slope (by omega) B
  have U : cls u = 0 := by
    obtain ⟨i,rfl⟩ : ∃ i, p=i+1 := ⟨p-1,by omega⟩
    exact a.detect hu X (by omega)
  have D := beta_vanish (by omega : 0 < p) (by decide : 0 < 1) pk hu U
  rw [← polar_one (by omega : 0 < p) pk hu C,D,map_zero,add_zero] at e
  rw [D,add_zero]
  have F := detect_cop a pr (by omega) hy.cycle e
  exact hy.primitive a.bottom.clean a.bottom.finite a.bottom.starts a.bottom.law l F
    (exterior_low a pd pr l)

end Q

end Barratt.Sym

end

/-! Testing a quadratic class after pullback and application of a
linear comparison killing the higher excess terms. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Q
open Steen.Space
variable {u v w : Op S} {x y : Op (loops S k)}

variable {z : Classes (space S k)}

theorem residual_zero (a : Stages S k d) (c : Stages T k d) (pd : 0 < d) (pk : 0 < k)
    (hp : d ≤ p) (l : 2*p < 3*d) (j : 2*p+1 < 2*d+k)
    (f : Map T S) (D : Classes (space T k) →ₗ[F₂] Classes U)
    (hi : ∀ i m, d ≤ i → 1 < m → m ≤ k → 2*i+m = 2*p+1 →
      ∀ u : Op S, Cycle (i+k) u → D (act k f (beta k i m u)) = 0)
    (h : z ∈ group (space S k) (2*p+k+1))
    (e : act k (twice f) (polar k a.law z) = 0) : D (act k f z) = 0 := by
  let P (v : Classes (space S k)) :=
    ∃ t, Pure d p t ∧ D (act k f v) = D t ∧ polar k c.law (act k f v) = polar k c.law t
  have pr : 0 < 2*p := by omega
  have H : P z := by
    refine generate_simple (P := P) a pd pk pr l j h ?_ ?_ ?_ ?_
    · exact ⟨0,Pure.zero _ _ pd hp,by rw [map_zero],by rw [map_zero]⟩
    · rintro _ _ ⟨v,hv,gv,ev⟩ ⟨w,hw,gw,ew⟩
      exact ⟨v+w,hv.add pd hp pk hw,by rw [map_add,map_add,map_add,gv,gw],
        by rw [map_add,map_add,map_add,ev,ew]⟩
    · intro i j hi hj e x y hx hy
      refine ⟨_,?_,rfl,rfl⟩
      have g : Cycle (2*p) (mult 0 x y) := e ▸ hx.prod hy
      rw [act_down _ pr g.mem,res_cls,rest_mult]
      exact Pure.product pd hp (Ordered.prod (hx.rest _) (hy.rest _) hi hj e)
    · intro i m gi gm hm em u hu
      by_cases q : m = 1
      · subst m
        have ti : i=p := by omega
        subst i
        refine ⟨_,?_,rfl,rfl⟩
        rw [act_beta _ (by omega : 0 < p) gm hu]
        exact Pure.first d (hu.rest _)
      · have hb := c.law.cop_low c.clean c.finite c.starts (hu.rest f) (by omega)
        exact ⟨0,Pure.zero _ _ pd hp,by rw [hi i m gi (by omega) hm em u hu,map_zero],
          by rw [act_beta _ (by omega : 0 < i) gm hu,polar_beta (by omega) (by omega : 1 < m)
            hm (hu.rest f) hb,map_zero]⟩
  obtain ⟨t,ht,et,gt⟩ := H
  rw [polar_act a c pd pk pr l j f h,e] at gt
  rw [et,ht.detect c pd hp pk l (by omega) gt.symm,map_zero]

end Q

end Barratt.Sym

end
