import Barratt.Sym.Mixed.Proj

/-! Functoriality and the constant map on the iterated cofiber. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Q
open Steen.Space
variable {u v w : Op S} {x y : Op (loops S k)}

theorem susp_id (S : Obj) (k : ℕ) : suspMap (ident S) k = ident _ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [suspMap,ih,Sus.map_id]; rfl

theorem susp_zero (S T : Obj) (k : ℕ) : suspMap (Map.zero S T) k = Map.zero _ _ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [suspMap,ih]
    apply Sus.map_ext
    intro X x
    rw [Sus.map_pole]
    exact (Sus.pole _).base

theorem induced_id (S : Obj) (k : ℕ) : induced k (ident S) = ident _ := by
  apply Cof.ext
  · rfl
  · rw [induced,Cof.induced_side,within_id,susp_id]
    have E (A : Obj) : Tent.fmap (ident A) = ident _ := Tent.ext (fun x => Tent.fmap_star _ x)
    rw [E]; rfl

theorem induced_zero (S T : Obj) (k : ℕ) : induced k (Map.zero S T) = Map.zero _ _ := by
  apply Cof.ext
  · rfl
  · rw [induced,Cof.induced_side,within_zero,susp_zero]
    apply Tent.ext
    intro X x
    change (Cof.side _).app ((Tent.fmap (Map.zero _ _)).app ((Tent.star _).app x)) = _
    rw [Tent.fmap_star]
    change (Cof.side _).app ((Tent.star _).app (Obj.pt _)) = _
    rw [Map.base]
    exact (Cof.side _).base

theorem induced_comp (k : ℕ) (f : Map S T) (g : Map T U) :
    induced k (f.then g) = (induced k f).then (induced k g) := by
  apply Cof.ext
  · rfl
  · rw [induced,Cof.induced_side,within_comp,susp_comp,Tent.fmap_comp]; rfl

theorem act_comp (k : ℕ) (f : Map S T) (g : Map T U) (z : Classes (space U k)) :
    act k f (act k g z) = act k (f.then g) z := by
  obtain ⟨a,rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (differential _)) z
  rw [act,act,act,induced_comp]; rfl

theorem act_id (k : ℕ) (S : Obj) (z : Classes (space S k)) : act k (ident S) z = z := by
  obtain ⟨a,rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (differential _)) z
  rw [act,induced_id]; rfl

theorem act_zero (S : Obj) {z : Classes (space T k)} (h : z ∈ group (space T k) n) :
    act k (Map.zero S T) z = 0 := by
  obtain ⟨u,h,rfl⟩ := h
  rw [act,induced_zero,res_cls,h.red.zero_map,map_zero]

theorem low_induced (k : ℕ) (f : Map S T) (u : Op (space T k)) :
    Cof.low (rest (induced k f) u) = rest (within f k) (Cof.low u) :=
  Cof.low_nat (epsilon_nat f k) u

theorem fst_induced (k : ℕ) (f : Map S T) (u : Op (space T k)) :
    Cof.fst (rest (induced k f) u) = rest f (Cof.fst u) := rfl

end Q

end Barratt.Sym

end

/-! The interchange of the additivity homotopy for the second
excess square is the connecting class of a cross product. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Q
open Steen.Space
variable {u v w : Op S} {x y : Op (loops S k)}

variable {z t : Op (space S k)}

theorem add_primitive (h : Cycle 80 u) (g : Cycle 80 v) {w : Op (space S 32)}
    (c : Cycle 130 w) (a : Cof.fst w =
      square 80 50 (u+v) + (square 80 50 u + square 80 50 v))
    (b : Cof.low w = 0) :
    ∃ t, Degree 129 t ∧ Reduced t ∧ diff t = w ∧
      Cof.fst t = mult 31 u v ∧ Cof.low t = 0 := by
  refine Cof.prescribed (n := 96) c (h.dim.mult g.dim 31) (h.red.mult _ _) ?_ b ?_
  · rw [a,diff_mult_succ 30,h.closed,g.closed,mult_zero,zero_mult,add_zero,add_zero,
      square_eq (by decide : 50 ≤ 80),square_eq (by decide : 50 ≤ 80),square_eq (by decide : 50 ≤ 80),
      mult_add,mult_right_add,mult_right_add]
    funext i z; simp only [Pi.add_apply]; grind
  · exact slope_mult_zero h.dim h.red g.dim g.red (by decide) (by decide) (by decide : 31 < 32)

theorem interchange (h : Cycle 80 u) (g : Cycle 80 v) {w : Op (space S 32)}
    (c : Cycle 129 w) (a : Cof.fst w = mult 31 u v + mult 31 v u) (b : Cof.low w = 0) :
    cls w = down S 32 96 (cls (mult 0 (slope 32 u) (slope 32 v))) := by
  have E := Cof.Rep.of_cycle (f := epsilon S 32) (r := 96) c
  have D := Cof.Rep.boundary (epsilon S 32) (by decide : 0 < 96)
    (h.dim.mult g.dim 32) (h.red.mult _ _)
  have f : diff (mult 32 u v) = Cof.fst w := by
    rw [a,diff_mult_succ 31,h.closed,g.closed,mult_zero,zero_mult,add_zero,add_zero]
  have F := E.add D
  rw [f,cancel,b,zero_add,add_zero] at F
  have H := (F.delta (by decide)).symm
  change cls w = down S 32 96 (cls (slope 32 (mult 32 u v))) at H
  rcases slope_mult_last h.red g.red 32 with e|e
  · rwa [e] at H
  · rwa [e,(g.slope (n := 48) (k := 32)).commute (h.slope (n := 48) (k := 32))] at H

theorem flip_primitive (s : Map S S) (h : Cycle 80 u) (g : Cycle 80 v)
    (e : rest s u = v) (f : rest s v = u) {w : Op (space S 32)}
    (d : Degree 129 w) (r : Reduced w) (l : rest (induced 32 s) (diff w) = diff w)
    (a : Cof.fst w = mult 31 u v) (b : Cof.low w = 0) :
    cls (w + rest (induced 32 s) w) =
      down S 32 96 (cls (mult 0 (slope 32 u) (slope 32 v))) := by
  refine interchange h g ⟨d.add (d.rest _),r.add (r.rest _),?_⟩ ?_ ?_
  · rw [diff_add,← rest_diff,l,cancel]
  · rw [Cof.fst_add,fst_induced,a,rest_mult,e,f]
  · rw [Cof.low_add,low_induced,b,rest_zero,add_zero]

end Q

end Barratt.Sym

end

/-! Projection onto the mixed summand of the cohomology of
the quadratic cofiber of a product. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Q
open Steen.Space
variable {u v w : Op S} {x y : Op (loops S k)}

variable {z : Classes (space (prod S T) k)}

def cut (S T : Obj) (k : ℕ) :
    Classes (space (prod S T) k) →ₗ[F₂] Classes (space (prod S T) k) :=
  LinearMap.id + ((act k (left S T)).comp (act k (axis S T)) +
    (act k (right S T)).comp (act k (other S T)))

theorem cut_eq (z : Classes (space (prod S T) k)) :
    cut S T k z = z + (act k (left S T) (act k (axis S T) z) +
      act k (right S T) (act k (other S T) z)) := rfl

theorem cut_fixed (l : act k (axis S T) z = 0) (r : act k (other S T) z = 0) :
    cut S T k z = z := by rw [cut_eq,l,r,map_zero,map_zero,zero_add,add_zero]

theorem cut_mem (h : z ∈ group (space (prod S T) k) n) :
    cut S T k z ∈ group (space (prod S T) k) n :=
  (group _ _).add_mem h ((group _ _).add_mem (act_mem _ (act_mem _ h)) (act_mem _ (act_mem _ h)))

theorem cut_axis (h : z ∈ group (space (prod S T) k) n) :
    act k (axis S T) (cut S T k z) = 0 := by
  rw [cut_eq,map_add,map_add,act_comp,act_comp k (axis _ _) (right _ _),
    show (axis S T).then (left S T) = ident _ from rfl,act_id,
    show (axis S T).then (right S T) = Map.zero S T from rfl,
    act_zero _ (act_mem _ h),add_zero,add_self]

theorem cut_other (h : z ∈ group (space (prod S T) k) n) :
    act k (other S T) (cut S T k z) = 0 := by
  rw [cut_eq,map_add,map_add,act_comp,act_comp k (other _ _) (right _ _),
    show (other S T).then (right S T) = ident _ from rfl,act_id,
    show (other S T).then (left S T) = Map.zero T S from rfl,
    act_zero _ (act_mem _ h),zero_add,add_self]

theorem cut_swap (z : Classes (space (prod S T) k)) :
    cut T S k (act k (swap T S) z) = act k (swap T S) (cut S T k z) := by
  rw [cut_eq,cut_eq,map_add,map_add,act_comp k (axis _ _),act_comp k (other _ _),
    act_comp k (swap _ _) (left _ _),act_comp k (swap _ _) (right _ _)]
  rw [show (axis T S).then (swap T S) = other S T from rfl,
    show (other T S).then (swap T S) = axis S T from rfl,add_comm (act k (left T S) _)]
  rfl

theorem cut_sq (h : z ∈ group (space (prod S T) k) n) (i : ℕ) :
    cut S T k (op _ n i z) = op _ n i (cut S T k z) := by
  rw [cut_eq,cut_eq,act_sq _ h,act_sq _ h,act_sq _ (act_mem _ h),
    act_sq _ (act_mem _ h),map_add,map_add]

theorem cut_upper (cs : Table.Clean S) (ct : Table.Clean T) (ft : FiniteType T)
    (a : Starts S d) (b : Starts T p) (h : z ∈ group (space (prod S T) k) n)
    (l : n < d+p) : proj (prod S T) k (cut S T k z) = 0 := by
  obtain ⟨w,hw,rfl⟩ := h
  rw [cut_eq,map_add,map_add,proj_act,proj_act,proj_act,proj_act]
  have E := low_split cs ct ft a b (Cof.fst_cycle hw) l
  rw [map_add] at E
  exact rev_add.mpr E

end Q

end Barratt.Sym

end

/-! The connecting map in product coordinates, its normalization
and compatibility with interchange and primary operations. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Q
open Steen.Space
variable {u v w : Op S} {x y : Op (loops S k)}

variable {z' : Op (prod (loops S k) (loops T k))}

def bridge (S T : Obj) (k r : ℕ) :=
  (down (prod S T) k r).comp (res (together S T k))

theorem bridge_eq (z' : Op (prod (loops S k) (loops T k))) :
    bridge S T k r (cls z') = down (prod S T) k r (cls (rest (together S T k) z')) := rfl

theorem bridge_swap (p : 0 < r) (h : Cycle r z') :
    act k (swap T S) (bridge S T k r (cls z')) =
      bridge T S k r (cls (rest (swap _ _) z')) := by
  rw [bridge_eq,act_down _ p (h.rest _).mem,res_cls,bridge_eq,rest_rest,rest_rest]
  have E : (within (swap T S) k).then (together S T k) =
      (together T S k).then (swap (loops T k) (loops S k)) := by
    change ((within (swap T S) k).then (within (left S T) k)).pair
      ((within (swap T S) k).then (within (right S T) k)) = _
    rw [← within_comp,← within_comp]
    rfl
  rw [E]

theorem bridge_sq (p : 0 < r) (h : Cycle r z') (i : ℕ) :
    op _ (r+k+1) i (bridge S T k r (cls z')) =
      bridge S T k (r+i) (cls (square r i z')) := by
  rw [bridge_eq,bridge_eq,rest_square]
  exact Cof.delta_sq _ p (h.rest _) i

theorem bridge_axis (p : 0 < r) (h : Cycle r z') :
    act k (axis S T) (bridge S T k r (cls z')) =
      down S k r (cls (rest (axis _ _) z')) := by
  rw [bridge_eq,act_down _ p (h.rest _).mem,res_cls,← both_axis,← rest_rest,
    rest_rest (both _ _ _),both_together,rest_id]

theorem bridge_other (p : 0 < r) (h : Cycle r z') :
    act k (other S T) (bridge S T k r (cls z')) =
      down T k r (cls (rest (other _ _) z')) := by
  rw [bridge_eq,act_down _ p (h.rest _).mem,res_cls,← both_other,← rest_rest,
    rest_rest (both _ _ _),both_together,rest_id]

theorem bridge_cut (p : 0 < r) (h : Cycle r z') :
    cut S T k (bridge S T k r (cls z')) = bridge S T k r (cls (prune z')) := by
  rw [cut_eq,bridge_axis p h,bridge_other p h,act_down _ p (h.rest _).mem,
    act_down _ p (h.rest _).mem,prune,map_add,map_add,map_add,map_add,res_cls,res_cls,
    bridge_eq,bridge_eq,rest_rest,rest_rest]
  rfl

theorem bridge_cross {z : Op (loops T k)} (h : Cycle i x) (g : Cycle j z)
    (e : i+j=r) (p : 0 < r) :
    cut S T k (bridge S T k r (cls (cross x z))) =
      bridge S T k r (cls (cross x z)) := by
  subst r
  apply cut_fixed
  · rw [bridge_axis p (h.cross g),cross,rest_mult]
    change down S k _ (cls (mult 0 x (rest (Map.zero _ _) z))) = _
    rw [g.red.zero_map,mult_zero,map_zero,map_zero]
  · rw [bridge_other p (h.cross g),cross,rest_mult]
    change down T k _ (cls (mult 0 (rest (Map.zero _ _) x) z)) = _
    rw [h.red.zero_map,zero_mult,map_zero,map_zero]

end Q

end Barratt.Sym

end
