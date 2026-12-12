import Barratt.Sym.Theta.Boundary
import Barratt.Sym.Mixed.Proj

/-! Natural primitives for additivity of the three inner operations,
normalized along both coordinate axes. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y : Type} {n m i j k d r p q : ℕ}
namespace Theta
open Steen.Space
variable {u v w : Op S}

def deviation (i : ℕ) (u v : Op S) := first i (u+v) + (first i u + first i v)

theorem deviation_nat (f : Map T S) (i : ℕ) (u v : Op S) :
    rest f (deviation i u v) = deviation i (rest f u) (rest f v) := by
  simp only [deviation,rest_add,first_nat]

theorem deviation_cycle (i : ℕ) (h : Cycle 130 u) (g : Cycle 130 v) :
    Cycle (133+i+1) (deviation i u v) := by
  rw [show 133+i+1=130+i+4 by omega]
  exact (first_cycle (h.add g) _).add ((first_cycle h _).add (first_cycle g _))

theorem deviation_zero (i : ℕ) (h : Cycle 130 u) (g : Cycle 130 v) :
    cls (deviation i u v) = 0 := by
  have E := ((h.add g).square i).congr_sq ((h.square i).add (g.square i)) (h.cls_add_sq g i) 4
  rw [(h.square i).cls_add_sq (g.square i) 4] at E
  rw [deviation,map_add,map_add,rev_add]
  exact E

theorem deviation_l (i : ℕ) (u : Op S) : deviation i 0 u = 0 := by
  rw [deviation,zero_add,first_zero,zero_add,cancel]

theorem deviation_r (i : ℕ) (u : Op S) : deviation i u 0 = 0 := by
  rw [deviation,add_zero,first_zero,add_zero,cancel]

abbrev Plane := prod (K 130) (K 130)
def fst := rest (left (K 130) (K 130)) (fund 130)
def snd := rest (right (K 130) (K 130)) (fund 130)
theorem c1 : Cycle 130 fst := (fund_cycle _).rest _
theorem c2 : Cycle 130 snd := (fund_cycle _).rest _

theorem exists_lambda (i : ℕ) : ∃ t : Op Plane, Degree (133+i) t ∧ Reduced t ∧
    diff t = deviation i fst snd ∧ rest (axis _ _) t = 0 ∧ rest (other _ _) t = 0 := by
  apply mixed_primitive (deviation_cycle i c1 c2) (deviation_zero i c1 c2)
  · rw [deviation_nat]
    change deviation i (fund 130) (rest (Map.zero (K 130) _) (fund 130)) = _
    rw [(fund_cycle _).red.zero_map,deviation_r]
  · rw [deviation_nat]
    change deviation i (rest (Map.zero (K 130) _) (fund 130)) (fund 130) = _
    rw [(fund_cycle _).red.zero_map,deviation_l]

def pair (h : Cycle 130 u) (g : Cycle 130 v) := (classify h).pair (classify g)
def lam (i : ℕ) (h : Cycle 130 u) (g : Cycle 130 v) :=
  rest (pair h g) (exists_lambda i).choose

theorem pair_fst (h : Cycle 130 u) (g : Cycle 130 v) : rest (pair h g) fst = u :=
  classify_fund h

theorem pair_snd (h : Cycle 130 u) (g : Cycle 130 v) : rest (pair h g) snd = v :=
  classify_fund g

theorem lam_dim (i : ℕ) (h : Cycle 130 u) (g : Cycle 130 v) :
    Degree (133+i) (lam i h g) := (exists_lambda i).choose_spec.1.rest _
theorem lam_red (i : ℕ) (h : Cycle 130 u) (g : Cycle 130 v) :
    Reduced (lam i h g) := (exists_lambda i).choose_spec.2.1.rest _
theorem lam_diff (i : ℕ) (h : Cycle 130 u) (g : Cycle 130 v) :
    diff (lam i h g) = deviation i u v := by
  rw [lam,← rest_diff,(exists_lambda i).choose_spec.2.2.1,deviation_nat,pair_fst,pair_snd]

theorem lam_nat (f : Map T S) (i : ℕ) (h : Cycle 130 u) (g : Cycle 130 v) :
    rest f (lam i h g) = lam i (h.rest f) (g.rest f) := by
  have E : f.then (pair h g) = pair (h.rest f) (g.rest f) := by
    change (f.then (classify h)).pair (f.then (classify g)) = _
    rw [classify_rest,classify_rest]; rfl
  rw [lam,rest_rest,E]; rfl

theorem lam_r (i : ℕ) (h : Cycle 130 u) : lam i h (Cycle.zero S 130) = 0 := by
  have E : pair h (Cycle.zero S 130) = (classify h).then (axis _ _) := by
    apply Map.ext
    intro X x
    exact Prod.ext rfl (Subtype.ext (eval_zero x))
  rw [lam,E,← rest_rest,(exists_lambda i).choose_spec.2.2.2.1,rest_zero]

theorem lam_l (i : ℕ) (h : Cycle 130 u) : lam i (Cycle.zero S 130) h = 0 := by
  have E : pair (Cycle.zero S 130) h = (classify h).then (other _ _) := by
    apply Map.ext
    intro X x
    exact Prod.ext (Subtype.ext (eval_zero x)) rfl
  rw [lam,E,← rest_rest,(exists_lambda i).choose_spec.2.2.2.2,rest_zero]

end Theta

end Barratt.Sym

end

/-! A universal expression for the error term under addition. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y : Type} {n m i j k d r p q : ℕ}
namespace Theta
open Steen.Space
variable {u v w : Op S}

def err (n k : ℕ) (u v t : Op S) :=
  corr n k t + mult (n-k+2) v u + mult (n-k+2) (diff t) (u+v)

theorem err_dim (h : Cycle (n+1) u) (g : Cycle (n+1) v) (d : Degree n w)
    (l : k ≤ n) : Degree (n+k) (err n k u v w) := by
  have E : n+1+(n+1)-(n-k+2) = n+k := by omega
  refine ((corr_dim d l).add ?_).add ?_
  · rw [← E]; exact g.dim.mult h.dim _
  · rw [← E]; exact d.diff.mult (h.add g).dim _

theorem err_red (n k : ℕ) (g : Reduced v) (b : Reduced w) (u : Op S) :
    Reduced (err n k u v w) := ((corr_red b n k).add (g.mult _ _)).add (b.diff.mult _ _)

theorem err_nat (f : Map T S) (n k : ℕ) (u v w : Op S) :
    rest f (err n k u v w) = err n k (rest f u) (rest f v) (rest f w) := by
  simp only [err,rest_add,rest_mult,corr_rest,rest_diff]

theorem err_diff (h : Cycle (n+1) u) (g : Cycle (n+1) v) (d : Degree n w)
    (l : k ≤ n) : diff (err n k u v w) = square (n+1) k (diff w+(u+v)) +
      (square (n+1) k u + square (n+1) k v) := by
  rw [err,diff_add,diff_add,corr_diff d l,d_corr_defect l,d_corr_defect l,
    h.closed,g.closed,diff_diff,(h.add g).closed,add_comm v u]
  simp only [zero_mult,mult_zero,add_zero]
  funext i z; simp only [Pi.add_apply]; grind

theorem err_r (n k : ℕ) (u : Op S) : err n k u 0 0 = 0 := by
  rw [err,corr_zero,diff_zero,zero_mult,zero_mult,zero_add,zero_add]

theorem err_l (n k : ℕ) (u : Op S) : err n k 0 u 0 = 0 := by
  rw [err,corr_zero,diff_zero,mult_zero,zero_mult,zero_add,zero_add]

theorem corr_err (l : k ≤ n) (u v w : Op S) :
    cls (corr n k (u+v+w)) = cls (corr n k u) + cls (corr n k v) +
      cls (err n k (diff u) (diff v) w) := by
  rw [corr_defect l,corr_defect l,diff_add,err,map_add,map_add]
  abel

def mistake (i : ℕ) (h : Cycle 130 u) (g : Cycle 130 v) :=
  err (133+i) (4-i) (first i u) (first i v) (lam i h g)

theorem f_cycle (h : Cycle 130 u) (i : ℕ) : Cycle (133+i+1) (first i u) := by
  rw [show 133+i+1=130+i+4 by omega]; exact first_cycle h i

theorem mistake_dim (h : Cycle 130 u) (g : Cycle 130 v) (l : i ≤ 4) :
    Degree 137 (mistake i h g) := by
  rw [show 137=133+i+(4-i) by omega]
  exact err_dim (f_cycle h _) (f_cycle g _) (lam_dim _ _ _) (by omega)

theorem mistake_red (i : ℕ) (h : Cycle 130 u) (g : Cycle 130 v) :
    Reduced (mistake i h g) := err_red _ _ (first_cycle g _).red (lam_red _ _ _) _

theorem mistake_nat (f : Map T S) (i : ℕ) (h : Cycle 130 u) (g : Cycle 130 v) :
    rest f (mistake i h g) = mistake i (h.rest f) (g.rest f) := by
  rw [mistake,err_nat,first_nat,first_nat,lam_nat]; rfl

theorem mistake_diff (i : ℕ) (h : Cycle 130 u) (g : Cycle 130 v) :
    diff (mistake i h g) = square (133+i+1) (4-i) (first i (u+v)) +
      (square (133+i+1) (4-i) (first i u) + square (133+i+1) (4-i) (first i v)) := by
  rw [mistake,err_diff (f_cycle h i) (f_cycle g i) (lam_dim i h g) (by omega : 4-i ≤ 133+i),
    lam_diff,deviation,add_assoc (first i (u+v)),cancel,add_zero]

theorem mistake_r (i : ℕ) (h : Cycle 130 u) : mistake i h (Cycle.zero S 130) = 0 := by
  rw [mistake,lam_r,first_zero,err_r]

theorem mistake_l (i : ℕ) (h : Cycle 130 u) : mistake i (Cycle.zero S 130) h = 0 := by
  rw [mistake,lam_l,first_zero,err_l]

end Theta

end Barratt.Sym

end

/-! A normalized binary operation of degree below 260 on
degree-130 cocycles is always exact. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y : Type} {n m i j k d r p q : ℕ}
namespace Theta
open Steen.Space
variable {u v w : Op S}

abbrev Binary := ∀ {S : Obj} {u v : Op S}, Cycle 130 u → Cycle 130 v → Op S

theorem Binary.congr (f : Binary) {a b : Op S} (h : Cycle 130 u) (g : Cycle 130 v)
    (x : Cycle 130 a) (y : Cycle 130 b) (e : u=a) (p : v=b) : f h g = f x y := by
  subst a b; rfl

theorem Binary.exact (f : Binary) (l : n < 260)
    (hc : Cycle n (f c1 c2))
    (nat : ∀ {S : Obj} (a : Map S Plane), rest a (f c1 c2) = f (c1.rest a) (c2.rest a))
    (el : ∀ {T : Obj} {x : Op T} (p : Cycle 130 x), f (Cycle.zero T 130) p = 0)
    (er : ∀ {T : Obj} {x : Op T} (p : Cycle 130 x), f p (Cycle.zero T 130) = 0)
    (h : Cycle 130 u) (g : Cycle 130 v) : cls (f h g) = 0 := by
  have E : cls (f c1 c2) = 0 := by
    refine mixed_low (clean_K _) (clean_K _) (finite_K _) (em_starts _) (em_starts _) hc l ?_ ?_
    · rw [nat,← er (fund_cycle 130)]
      exact f.congr _ _ _ _ rfl ((fund_cycle 130).red.zero_map (T := K 130))
    · rw [nat,← el (fund_cycle 130)]
      exact f.congr _ _ _ _ ((fund_cycle 130).red.zero_map (T := K 130)) rfl
  have D := congrArg (res (pair h g)) E
  rwa [res_cls,nat,f.congr _ _ h g (pair_fst h g) (pair_snd h g),map_zero] at D

theorem lam_symm (i : ℕ) (l : i ≤ 2) (h : Cycle 130 u) (g : Cycle 130 v) :
    cls (lam i h g) = cls (lam i g h) := by
  rw [← rev_add,← map_add]
  let f : Binary := fun a b => lam i a b + lam i b a
  refine Binary.exact f (n := 133+i) (by omega) ?_ ?_ ?_ ?_ h g
  · refine ⟨(lam_dim i _ _).add (lam_dim i _ _),(lam_red i _ _).add (lam_red i _ _),?_⟩
    rw [show f c1 c2 = lam i c1 c2 + lam i c2 c1 from rfl,diff_add,lam_diff,lam_diff,
      deviation,deviation,add_comm snd fst,add_comm (first i snd) (first i fst),cancel]
  · intro T a; simp only [f,rest_add,lam_nat]
  · intro T x p; simp only [f,lam_l,lam_r,zero_add]
  · intro T x p; simp only [f,lam_l,lam_r,zero_add]

end Theta

end Barratt.Sym

end

/-! Vanishing of the normalized binary defect of the secondary operation. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y : Type} {n m i j k d r p q : ℕ}
namespace Theta
open Steen.Space
variable {u v w : Op S}

def difference (h : Cycle 130 u) (g : Cycle 130 v) :=
  Z (h.add g) + (Z h+Z g) + (mistake 0 h g + mistake 1 h g + mistake 2 h g)

theorem Z_congr (h : Cycle 130 u) (g : Cycle 130 v) (e : u=v) : Z h = Z g := by
  subst v; rfl

theorem difference_cycle (h : Cycle 130 u) (g : Cycle 130 v) :
    Cycle 137 (difference h g) := by
  refine ⟨((Z_dim _).add ((Z_dim _).add (Z_dim _))).add
      (((mistake_dim h g (by decide : 0 ≤ 4)).add (mistake_dim h g (by decide : 1 ≤ 4))).add
        (mistake_dim h g (by decide : 2 ≤ 4))),
    ((Z_red _).add ((Z_red _).add (Z_red _))).add
      (((mistake_red _ _ _).add (mistake_red _ _ _)).add (mistake_red _ _ _)),?_⟩
  simp only [difference,diff_add,Z_diff,relation,mistake_diff]
  norm_num only [Nat.reduceAdd,Nat.reduceSub]
  rw [← cancel (relation (u+v) + (relation u + relation v))]
  unfold relation
  abel

theorem difference_nat (f : Map T S) (h : Cycle 130 u) (g : Cycle 130 v) :
    rest f (difference h g) = difference (h.rest f) (g.rest f) := by
  simp only [difference,rest_add,Z_nat,mistake_nat]

theorem difference_l (h : Cycle 130 u) : difference (Cycle.zero S 130) h = 0 := by
  simp only [difference,Z_zero,mistake_l,zero_add,add_zero]
  rw [Z_congr _ h (zero_add _),cancel]

theorem difference_r (h : Cycle 130 u) : difference h (Cycle.zero S 130) = 0 := by
  simp only [difference,Z_zero,mistake_r,add_zero]
  rw [Z_congr _ h (add_zero _),cancel]

theorem difference_cls (h : Cycle 130 u) (g : Cycle 130 v) :
    cls (Z (h.add g)) + (cls (mistake 0 h g) + cls (mistake 1 h g) + cls (mistake 2 h g)) =
      cls (Z h) + cls (Z g) := by
  have E := Binary.exact (@difference) (by decide : 137 < 260) (difference_cycle _ _)
    (fun f => difference_nat f _ _) (@difference_l) (@difference_r) h g
  rw [difference,map_add,map_add,add_right_comm,rev_add] at E
  simpa only [map_add] using E

end Theta

end Barratt.Sym

end

/-! Additivity with coherent choices of the three primitives. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y : Type} {n m i j k d r p q : ℕ}
namespace Theta
open Steen.Space
variable {u v w : Op S}

def Witness.sum (a : Witness i u) (b : Witness i v) (h : Cycle 130 u) (g : Cycle 130 v) :
    Witness i (u+v) where
  co := a.co+b.co+lam i h g
  dim := (a.dim.add b.dim).add (lam_dim _ _ _)
  red := (a.red.add b.red).add (lam_red _ _ _)
  eq := by
    rw [diff_add,diff_add,a.eq,b.eq,lam_diff,deviation,add_left_comm,cancel,add_zero]

theorem Witness.corr_sum (a : Witness i u) (b : Witness i v) (h : Cycle 130 u) (g : Cycle 130 v) :
    cls (corr (133+i) (4-i) (a.sum b h g).co) =
      cls (corr (133+i) (4-i) a.co) + cls (corr (133+i) (4-i) b.co) +
      cls (mistake i h g) := by
  simp only [sum,corr_err (by omega : 4-i ≤ 133+i),a.eq,b.eq,mistake]

namespace Data

def sum (t w : Data S) : Data S :=
  ⟨t.val+w.val,t.cycle.add w.cycle,t.a.sum w.a t.cycle w.cycle,
    t.b.sum w.b t.cycle w.cycle,t.c.sum w.c t.cycle w.cycle⟩

theorem theta_sum (t w : Data S) : cls (t.sum w).theta = cls t.theta + cls w.theta := by
  have ha := t.a.corr_sum w.a t.cycle w.cycle
  have hb := t.b.corr_sum w.b t.cycle w.cycle
  have hc := t.c.corr_sum w.c t.cycle w.cycle
  norm_num only [Nat.reduceAdd,Nat.reduceSub] at ha hb hc
  simp only [theta,sum,map_add,ha,hb,hc]
  have E := difference_cls t.cycle w.cycle
  calc
    _ = cls (Z (t.cycle.add w.cycle)) +
        (cls (mistake 0 t.cycle w.cycle) + cls (mistake 1 t.cycle w.cycle) +
        cls (mistake 2 t.cycle w.cycle)) +
        ((cls (corr 133 4 t.a.co)+cls (corr 134 3 t.b.co)+cls (corr 135 2 t.c.co)) +
        (cls (corr 133 4 w.a.co)+cls (corr 134 3 w.b.co)+cls (corr 135 2 w.c.co))) := by abel
    _ = _ := by rw [E]; abel

theorem theta_translate (t : Data S) (d : Degree 129 u) (b : Reduced u) :
    cls (t.sum (standardData d b)).theta = cls t.theta := by
  rw [theta_sum,standard_exact,add_zero]

end Data

end Theta

end Barratt.Sym

end

/-! Polarization of the secondary operation before any quotient by
primary indeterminacy. The chosen cochain t records the first defect. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y : Type} {n m i j k d r p q : ℕ}
namespace Theta
open Steen.Space
variable {u v w : Op S}

namespace Data

variable (a : Data S) (m l r : Map T S) {t : Op T}

def join (d : Degree 129 t) (b : Reduced t) :=
  ((a.pre l).sum (a.pre r)).sum (standardData d b)

theorem join_val (d : Degree 129 t) (b : Reduced t)
    (e : diff t = rest m a.val + (rest l a.val + rest r a.val)) :
    (a.pre m).val = (a.join l r d b).val := by
  change rest m a.val = (rest l a.val + rest r a.val) + diff t
  rw [e,add_left_comm,cancel,add_zero]

theorem polar (d : Degree 129 t) (b : Reduced t)
    (e : diff t = rest m a.val + (rest l a.val + rest r a.val)) :
    let z := a.join l r d b
    let x := rest m a.a.co + z.a.co
    let y := rest m a.b.co + z.b.co
    let w := rest m a.c.co + z.c.co
    Cycle 133 x ∧ Cycle 134 y ∧ Cycle 135 w ∧
    res m (cls a.theta) + (res l (cls a.theta) + res r (cls a.theta)) =
      op T 133 4 (cls x) + op T 134 3 (cls y) + op T 135 2 (cls w) := by
  let z := a.join l r d b
  have E := a.join_val m l r d b e
  refine ⟨(a.pre m).a.together z.a E,(a.pre m).b.together z.b E,
    (a.pre m).c.together z.c E,?_⟩
  have R := (a.pre m).change (a.join l r d b) E
  rw [join,theta_translate,theta_sum] at R
  rw [res_cls,res_cls,res_cls,theta_nat,theta_nat,theta_nat]
  exact R

theorem join_a (d : Degree 129 t) (b : Reduced t) :
    (a.join l r d b).a.co =
    (rest l a.a.co + rest r a.a.co + lam 0 (a.cycle.rest l) (a.cycle.rest r)) +
      corr 129 4 t + lam 0 ((a.cycle.rest l).add (a.cycle.rest r)) (d_cycle d b) := rfl

end Data

theorem flip_add (s : Map S S) (u v : Op S) :
    cls (u+v) + res s (cls (u+v)) =
    cls u + res s (cls u) + (cls v + res s (cls v)) := by
  rw [map_add,map_add (res s),add_add_add_comm]

theorem flip_lam (s : Map S S) (h : Cycle 130 u) (g : Cycle 130 v)
    (l : rest s u = v) (r : rest s v = u) :
    cls (lam 0 h g) + res s (cls (lam 0 h g)) = 0 := by
  rw [res_cls,lam_nat,Binary.congr (fun a b => lam 0 a b) _ _ g h l r,
    lam_symm 0 (by decide) h g,add_self]

theorem flip_fixed (s : Map S S) (h : Cycle 130 u) (g : Cycle 130 v)
    (l : rest s u = u) (r : rest s v = v) :
    cls (lam 0 h g) + res s (cls (lam 0 h g)) = 0 := by
  rw [res_cls,lam_nat,Binary.congr (fun a b => lam 0 a b) _ _ h g l r,add_self]

end Theta

end Barratt.Sym

end

/-! The interchange of the first witness is the primary square
of the interchange of the initial additivity primitive. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y : Type} {n m i j k d r p q : ℕ}
namespace Theta
open Steen.Space
variable {u v w : Op S}

namespace Data

variable (a : Data S) (m l r : Map T S) (s : Map T T) {t : Op T}

theorem flip_join (d : Degree 129 t) (b : Reduced t)
    (sl : s.then l = r) (sr : s.then r = l) (st : rest s (diff t) = diff t) :
    let x := (a.join l r d b).a.co
    cls x + res s (cls x) = op T 129 4 (cls (t + rest s t)) := by
  have E : rest s (rest l a.val) = rest r a.val := by rw [rest_rest,sl]
  have F : rest s (rest r a.val) = rest l a.val := by rw [rest_rest,sr]
  have G : rest s (rest l a.val + rest r a.val) = rest l a.val + rest r a.val := by
    rw [rest_add,E,F,add_comm]
  have H : cls (rest l a.a.co + rest r a.a.co) + res s (cls (rest l a.a.co + rest r a.a.co)) = 0 := by
    rw [res_cls,rest_add,rest_rest,rest_rest,sl,sr,add_comm (rest r a.a.co),add_self]
  dsimp only
  rw [join_a,flip_add,flip_add,flip_add,flip_fixed _ _ _ G st,flip_lam _ _ _ E F,H,
    zero_add,zero_add,add_zero,res_cls,corr_rest]
  exact corr_change d b (d.rest s) (b.rest s) (by rw [← rest_diff,st]) (by decide) (by decide)

theorem interchange (d : Degree 129 t) (b : Reduced t)
    (e : diff t = rest m a.val + (rest l a.val + rest r a.val))
    (sl : s.then l = r) (sr : s.then r = l) (st : rest s (diff t) = diff t)
    (sm : cls (rest m a.a.co) = res s (cls (rest m a.a.co))) :
    ∃ x y w, Cycle 133 x ∧ Cycle 134 y ∧ Cycle 135 w ∧
      res m (cls a.theta) + (res l (cls a.theta) + res r (cls a.theta)) =
        op T 133 4 (cls x) + op T 134 3 (cls y) + op T 135 2 (cls w) ∧
      cls x + res s (cls x) = op T 129 4 (cls (t + rest s t)) := by
  have P := a.polar m l r d b e
  refine ⟨_,_,_,P.1,P.2.1,P.2.2.1,P.2.2.2,?_⟩
  rw [flip_add,rev_add.mpr sm,zero_add]
  exact a.flip_join l r s d b sl sr st

end Data

end Theta

end Barratt.Sym

end
