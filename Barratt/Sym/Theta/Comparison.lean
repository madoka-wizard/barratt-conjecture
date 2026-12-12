import Barratt.Sym.Theta.First
import Barratt.Sym.Q.Residual

/-! The two Cartan expansions controlling the diagonal term. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y : Type} {n m i j k d r p q : ℕ}
namespace Theta
open Steen.Space
variable {u v w : Op S}

theorem left_off (c : Table.Clean S) (h : Cycle p u) (g : Cycle q v)
    (e : cls u = 0) : cls (cross u v) = 0 := by
  rw [h.change_cross c c (Cycle.zero S p) g g (by rw [e,map_zero]) rfl,zero_cross,map_zero]

theorem right_off (c : Table.Clean S) (h : Cycle p u) (g : Cycle q v)
    (e : cls v = 0) : cls (cross u v) = 0 := by
  rw [h.change_cross c c h g (Cycle.zero S q) rfl (by rw [e,map_zero]),cross,rest_zero,
    mult_zero,map_zero]

theorem three_off (h : Cycle p u) (e : cls (square p 2 u) = 0) :
    cls (square p 3 u) = 0 := by
  rw [← adem12 h,← op_cycle (h.square 2),e,map_zero]

theorem twice_four (h : Cycle p u) (e : cls (square p 1 u) = 0) (g : cls (square p 2 u) = 0) :
    cls (square (p+4) 4 (square p 4 u)) = 0 := by
  rw [adem44 h,← op_cycle (h.square 1),← op_cycle (h.square 2),e,g,map_zero,map_zero,zero_add]

theorem diag_four (c : Table.Clean S) (h : Cycle 48 u) (e : cls (square 48 2 u) = 0) :
    cls (square 96 4 (cross u u)) =
      cls (cross u (square 48 4 u)) + cls (cross (square 48 4 u) u) := by
  have E := cartan_cross h h 4
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,
    Nat.reduceSub,h.identity_sq] at E
  have F := three_off h e
  rw [right_off c (h.square 1) (h.square 3) F,left_off c (h.square 2) (h.square 2) e,
    left_off c (h.square 3) (h.square 1) F,add_zero,add_zero,add_zero] at E
  exact E

theorem single_four (c : Table.Clean S) (h : Cycle 48 u)
    (e : cls (square 48 1 u) = 0) (g : cls (square 48 2 u) = 0) :
    cls (square 100 4 (cross u (square 48 4 u))) =
      cls (cross (square 48 4 u) (square 48 4 u)) := by
  have E := cartan_cross h (h.square 4) 4
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,
    Nat.reduceSub,h.identity_sq,(h.square 4).identity_sq] at E
  rw [right_off c h ((h.square 4).square 4) (twice_four h e g),
    left_off c (h.square 1) ((h.square 4).square 3) e,
    left_off c (h.square 2) ((h.square 4).square 2) g,
    left_off c (h.square 3) ((h.square 4).square 1) (three_off h g),
    zero_add,zero_add,zero_add,zero_add] at E
  exact E

theorem flip_symm (c : Table.Clean S) (h : Cycle 48 u) (e : cls (square 48 2 u) = 0)
    {x : Op (prod S S)} (g : cls (x + rest (swap _ _) x) = cls (square 96 4 (cross u u))) :
    cls (x + cross u (square 48 4 u)) =
      cls (rest (swap _ _) (x + cross u (square 48 4 u))) := by
  rw [← rev_add,rest_add,map_add,map_add,cross_swap h (h.square 4),
    add_add_add_comm,← map_add,g,diag_four c h e,add_self]

end Theta

end Barratt.Sym

end

/-! A gap on one factor kills every mixed class in degrees 102
and 103. This removes the second and third witnesses. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y : Type} {n m i j k d r p q : ℕ}
namespace Theta
open Steen.Space
variable {u v w : Op S}

open Q

def Hole (n : ℕ) := n=49 ∨ n=50 ∨ n=51 ∨ n=54 ∨ n=55
def Gap (g : Map T S) := ∀ ⦃n : ℕ⦄, Hole n → ∀ ⦃u : Op S⦄, Cycle n u → cls (rest g u) = 0

theorem Gap.mixed {g : Map T S} (e : Gap g) (cs : Table.Clean S) (ct : Table.Clean T)
    (fs : FiniteType S) (a : Starts S 48) {x : Op (prod S S)} (h : Trim n x)
    (l : 102 ≤ n) (r : n ≤ 103) : cls (rest (twice g) x) = 0 := by
  rw [← res_cls]
  refine Trim.generate (P := fun z => res (twice g) z = 0) cs fs a h (map_zero _) ?_ ?_
  · intro _ _ u v; rw [map_add,u,v,add_zero]
  · intro p q hp hq t u v hu hv
    rw [res_cls,twice_cross]
    have H : Hole p ∨ Hole q := by unfold Hole; omega
    rcases H with L|R
    · exact left_off ct (hu.rest _) (hv.rest _) (e L hu)
    · exact right_off ct (hu.rest _) (hv.rest _) (e R hv)

theorem Gap.witness {g : Map T S} (e : Gap g) (cs : Table.Clean S) (ct : Table.Clean T)
    (fs : FiniteType S) (a : Starts S 48)
    {x y w : Op (prod S S)} (h : Trim 101 y) (l : Trim 102 w) :
    cls (rest (twice g) (combination x y w)) =
      cls (rest (twice g) (square 100 4 x)) := by
  have Y := e.mixed cs ct fs a (h.square 2) (by decide) (by decide)
  have W := e.mixed cs ct fs a l (by decide) (by decide)
  rw [combination,rest_add,rest_add,map_add,map_add,rest_square (twice g) 101,
    rest_square (twice g) 102,← op_cycle (l.toCycle.rest _),W,map_zero,
    ← adem12 (h.toCycle.rest _),← op_cycle ((h.toCycle.rest _).square 2),
    ← rest_square,Y,map_zero,add_zero,add_zero]

theorem Gap.diag {g : Map T S} (e : Gap g) (ct : Table.Clean T) (h : Cycle 48 u) :
    cls (rest (twice g) (square 100 4 (cross u (square 48 4 u)))) =
      cls (rest (twice g) (cross (square 48 4 u) (square 48 4 u))) := by
  have h₁ := e (by unfold Hole; decide : Hole 49) (h.square 1)
  have h₂ := e (by unfold Hole; decide : Hole 50) (h.square 2)
  rw [rest_square] at h₁ h₂
  rw [rest_square,twice_cross,twice_cross,rest_square]
  exact single_four ct (h.rest _) h₁ h₂

end Theta

end Barratt.Sym

end

/-! The symmetric part of the interchange is absorbed by a primary
operation. After the gap, the remaining term is precisely diagonal. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y : Type} {n m i j k d r p q : ℕ}
namespace Theta
open Steen.Space
variable {u v w : Op S}

open Q

def extra (x : Op (prod S S)) (u : Op S) := x + cross u (square 48 4 u)
def diagonal (u : Op S) := cross (square 48 4 u) (square 48 4 u)

theorem extra_trim {x : Op (prod S S)} (hx : Trim 100 x) (h : Cycle 48 u) :
    Trim 100 (extra x u) := hx.add (Trim.cross h (h.square 4))

theorem diagonal_trim (h : Cycle 48 u) : Trim 104 (diagonal u) :=
  Trim.cross (h.square 4) (h.square 4)

theorem Gap.cancel {g : Map T S} (e : Gap g) (cs : Table.Clean S) (ct : Table.Clean T)
    (fs : FiniteType S) (a : Starts S 48)
    {x y w : Op (prod S S)} (hx : Trim 100 x) (hy : Trim 101 y) (hw : Trim 102 w)
    (h : Cycle 48 u) :
    cls (rest (twice g) (combination x y w)) +
      cls (rest (twice g) (square 100 4 (extra x u))) =
        cls (rest (twice g) (diagonal u)) := by
  have B : Cycle 100 (cross u (square 48 4 u)) := h.cross (h.square 4)
  have H := congrArg (res (twice g)) (hx.toCycle.cls_add_sq B 4)
  rw [map_add,res_cls,res_cls,res_cls,e.diag ct h] at H
  rw [e.witness cs ct fs a hy hw,extra,H,← add_assoc,add_self,zero_add]; rfl

theorem polar_diagonal (a : Stages S 32 48) (h : Cycle 80 u) :
    polar 32 a.law (beta 32 52 1 (square 80 4 u)) =
      bridge S S 32 104 (cls (diagonal (slope 32 u))) := by
  have G := h.square 4
  have C := a.law.cop_low a.clean a.finite a.starts G (by decide)
  rw [polar_one (p := 52) (k := 32) (by decide) (by decide) G C,
    slope_square (k := 32) (n := 48) h.dim h.red]; rfl

theorem polar_extra (a : Stages S 32 48) {u : Op (loops S 32)} (h : Cycle 48 u)
    (e : cls (square 48 2 u) = 0)
    {x : Op (prod (loops S 32) (loops S 32))} (t : Trim 100 x)
    (g : cls (x + rest (swap _ _) x) = cls (square 96 4 (cross u u))) :
    ∃ z, z ∈ group (space S 32) 133 ∧ polar 32 a.law (op (space S 32) 133 4 z) =
      bridge S S 32 104 (cls (square 100 4 (extra x u))) := by
  have H := extra_trim t h
  obtain ⟨z,hz,ez⟩ := polar_surj a (by decide) (by decide) (by decide : 0 < 100)
    (by decide) H (flip_symm a.bottom.clean h e g)
  refine ⟨z,hz,?_⟩
  have Z : z ∈ group (space S 32) 133 := hz
  rw [polar_sq _ Z,ez]
  exact bridge_sq (by decide) H.toCycle 4

end Theta

end Barratt.Sym

end

/-! Isolating the class of the first excess square after polarization. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y : Type} {n m i j k d r p q : ℕ}
namespace Theta
open Steen.Space
variable {u v w : Op S}

open Q

variable (a : Stages S 32 48) (c : Stages T 32 48) (f : Map T S)
variable (e : Gap (within f 32))

include c e in
theorem diagonal_polar (h : Cycle 80 u) (b : cls (square 48 2 (slope 32 u)) = 0)
    {x y w : Op (prod (loops S 32) (loops S 32))} (hx : Trim 100 x)
    (hy : Trim 101 y) (hw : Trim 102 w)
    (g : cls (x + rest (swap _ _) x) = cls (square 96 4 (cross (slope 32 u) (slope 32 u))))
    {z : Classes (space S 32)} (q : polar 32 a.law z = bridge S S 32 104 (cls (combination x y w))) :
    ∃ t, t ∈ group (space S 32) 133 ∧
      act 32 (twice f) (polar 32 a.law
        (z + op (space S 32) 133 4 t + beta 32 52 1 (square 80 4 u))) = 0 := by
  have H := h.slope (k := 32) (n := 48)
  obtain ⟨t,mt,pt⟩ := polar_extra a H b hx g
  have P := (combination_trim hx hy hw).toCycle
  have R : Cycle 104 (square 100 4 (extra x (slope 32 u))) := (extra_trim hx H).toCycle.square 4
  have G := (diagonal_trim H).toCycle
  refine ⟨t,mt,?_⟩
  rw [map_add (polar 32 a.law),map_add (polar 32 a.law),q,pt,polar_diagonal a h,map_add,map_add,
    bridge_nat _ (by decide) P,bridge_nat _ (by decide) R,bridge_nat _ (by decide) G,
    ← map_add,e.cancel a.bottom.clean c.bottom.clean a.bottom.finite a.bottom.starts hx hy hw H,
    add_self]

end Theta

end Barratt.Sym

end

/-! All higher excess classes in degree 104 disappear after pullback
through the gap, apart from the ninth excess of the bottom generator. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y : Type} {n m i j k d r p q : ℕ}
namespace Theta
open Steen.Space
variable {u v w : Op S}

open Q

namespace StageOne

theorem upper48 {y : Op attach.total} (h : Cycle 80 y) :
    cls y = 0 ∨ cls y = cls upper := by
  have E := Attach.starts_gem weight_lower (by decide : 80 < 81) (h.rest attach.inc)
  obtain ⟨z,hz,ez⟩ := attach.from_base (clean_K _) (em_starts _) lower h E (by decide)
  rw [ez,← res_cls]
  rcases Index.initial (by decide : 0 < 80) hz with g|g
  · left; rw [g,map_zero]
  · right; rw [g]; rfl

theorem bottom_sq2 : cls (square 48 2 bottom) = 0 := by
  rw [bottom,← slope_square (n := 48) (k := 32) upper_cycle.dim upper_cycle.red,
    slope_congr (upper_cycle.square 2).red (Reduced.zero _) (by rw [sq2,map_zero]),slope_zero,map_zero]

variable (c : Stages T 32 48) (f : Map T attach.total) (e : Gap (within f 32))
  (D : Classes (space T 32) →ₗ[F₂] Classes U)

include c e in
theorem pull_vanish {x : Op attach.total} (hx : Cycle (p+32) x) (q : Hole p) :
    cls (rest f x) = 0 := by
  unfold Hole at q
  have G := e q hx.slope
  rw [← slope_rest] at G
  obtain ⟨j,rfl⟩ : ∃ j, p=j+1 := ⟨p-1,by omega⟩
  exact c.detect (hx.rest _) G (by omega)

include c e in
theorem excess (H : D (act 32 f (beta 32 48 9 upper)) = 0)
    (i m : ℕ) (hi : 48 ≤ i) (hm : 1 < m) (hk : m ≤ 32) (l : 2*i+m=2*52+1)
    (x : Op attach.total) (hx : Cycle (i+32) x) : D (act 32 f (beta 32 i m x)) = 0 := by
  by_cases q : i=48
  · subst i
    have em : m=9 := by omega
    subst m
    rcases upper48 hx with g|g
    · rw [beta_vanish (p := 48) (k := 32) (by decide) (by decide : 0 < 9)
        (by decide) hx g,map_zero,map_zero]
    · rw [beta_well (p := 48) (k := 32) (by decide) (by decide : 0 < 9)
        (by decide) hx upper_cycle g,H]
  · have Z := pull_vanish c f e hx (by unfold Hole; omega)
    rw [act_beta _ (by omega : 0 < i) (by omega : 0 < m) hx,
      beta_vanish (by omega : 0 < i) (by omega : 0 < m) hk (hx.rest _) Z,map_zero]

end StageOne

end Theta

end Barratt.Sym

end

/-! The diagonal class equals the secondary class modulo primary
and higher excess contributions. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y : Type} {n m i j k d r p q : ℕ}
namespace Theta
open Steen.Space
variable {u v w : Op S}

open Q

namespace StageOne

variable (c : Stages T 32 48) (f : Map T attach.total) (e : Gap (within f 32))
  (D : Classes (space T 32) →ₗ[F₂] Classes U)

include c e in

theorem compare
    (H : D (act 32 f (beta 32 48 9 upper)) = 0)
    (L : ∀ t, t ∈ group (space attach.total 32) 133 →
      D (act 32 f (op (space attach.total 32) 133 4 t)) = 0) :
    D (act 32 f (beta 32 52 1 (square 80 4 upper))) =
      D (act 32 f (cls data.theta)) := by
  obtain ⟨x,y,w,hx,hy,hw,q,g⟩ := polarization
  obtain ⟨t,mt,pt⟩ := diagonal_polar stages c f e upper_cycle bottom_sq2 hx hy hw g q
  have B : beta 32 52 1 (square 80 4 upper) ∈ group (space attach.total 32) 137 :=
    beta_mem (p := 52) (k := 32) (r := 104) (by decide) (by decide) (by decide)
      (upper_cycle.square 4)
  have G : op (space attach.total 32) 133 4 t ∈ group (space attach.total 32) 137 := op_mem mt 4
  have Z := (group _ 137).add_mem ((group _ 137).add_mem data.theta_cycle.mem G) B
  have E := residual_zero stages c (by decide) (by decide) (by decide : 48 ≤ 52)
    (by decide) (by decide) f D (excess c f e D H) Z pt
  simp only [map_add,L t mt,add_zero] at E
  exact (rev_add.mp E).symm

end StageOne

end Theta

end Barratt.Sym

end
