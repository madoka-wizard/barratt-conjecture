import Barratt.Sym.Cof.Map

/-! Suspension and loop adjunction in the tuple model. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i k d : ℕ}

def dot : Obj where
  el _ := Unit
  res _ := id
  pt := ()
  res_pt _ := rfl
  res_id _ := rfl
  res_res _ _ _ := rfl

abbrev sus (S : Obj) := Cof.obj (Map.zero S dot)

namespace Sus
open Tent Cof

def map (f : Map S T) : Map (sus S) (sus T) :=
  induced (f := Map.zero S dot) (g := Map.zero T dot) (a := f) (c := ident dot) rfl

def pole (S : Obj) : Map S (path (sus S)) :=
  (star S).then (pathMap (Cof.side (Map.zero S dot)))

theorem pole_off (x : S.el X) : (sus S).res some ((pole S).app x) = (sus S).pt := by
  change (sus S).res some ((Cof.side (Map.zero S dot)).app ((star S).app x)) = _
  rw [← Map.natural,← inc_app]
  have e := congrArg (fun r => r.app x) (Cof.join (Map.zero S dot))
  exact e.symm

def adjunct (p : Map (sus S) T) : Map S (loop T) where
  app x := ⟨p.app ((pole S).app x),by
    change T.res some (p.app ((pole S).app x)) = T.pt
    rw [← Map.natural,pole_off,Map.base]⟩
  base := by
    intro X
    apply Subtype.ext
    exact (congrArg (@p.app (Option X)) ((pole S).base (X := X))).trans p.base
  natural := by
    intro X Y g x
    apply Subtype.ext
    change p.app ((pole S).app (S.res g x)) = T.res (Option.map g) (p.app ((pole S).app x))
    rw [Map.natural,← p.natural]; rfl

def assemble (q : Map S (loop T)) : Map (sus S) T :=
  paste (f := Map.zero S dot) (Map.zero dot T) (spread (q.then (fiber T))) (by
    rw [spread_inc]
    exact Map.ext fun x => (q.app x).2.symm)

theorem assemble_pole (q : Map S (loop T)) (x : S.el X) :
    (assemble q).app ((pole S).app x) = (q.app x).1 :=
  spread_star (q.then (fiber T)) x

theorem adjunct_assemble (q : Map S (loop T)) : adjunct (assemble q) = q :=
  Map.ext fun x => Subtype.ext (assemble_pole q x)

theorem map_ext {p q : Map (sus S) T}
    (h : ∀ {X : Type} (x : S.el X), p.app ((pole S).app x) = q.app ((pole S).app x)) :
    p=q := by
  apply Cof.ext
  · apply Map.ext
    intro X x
    have e : x = dot.pt := rfl
    rw [e,Map.base,Map.base]
  apply Tent.ext
  intro X x
  exact h x

theorem assemble_adjunct (p : Map (sus S) T) : assemble (adjunct p) = p :=
  map_ext fun x => assemble_pole (adjunct p) x

theorem map_pole (f : Map S T) (x : S.el X) :
    (map f).app ((pole S).app x) = (pole T).app (f.app x) :=
  congrArg (Cof.side (Map.zero T dot)).app (fmap_star f x)

theorem map_comp (p : Map S T) (q : Map T U) :
    map (p.then q) = (map p).then (map q) := by
  apply map_ext
  intro X x
  change _ = (map q).app ((map p).app ((pole S).app x))
  rw [map_pole,map_pole,map_pole]; rfl

theorem map_id (S : Obj) : map (ident S) = ident (sus S) :=
  map_ext fun x => map_pole _ x

theorem compose_map (f : Map S T) (u : Map (sus T) U) :
    adjunct ((map f).then u) = f.then (adjunct u) :=
  Map.ext fun x => Subtype.ext (congrArg u.app (map_pole f x))

theorem map_compose (u : Map (sus S) T) (f : Map T U) :
    adjunct (u.then f) = (adjunct u).then (loopMap f) := rfl

end Sus

end Barratt.Sym

end

/-! The second coordinate computes the cohomology suspension
isomorphism. The formulas for coproducts and squares are strict. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Sus
variable {S T U V : Obj} {X Y Z : Type} {n m i k d : ℕ}

variable {u v : Op (sus S)} {x : Op S}

def lower (u : Op (sus S)) := Cof.snd (f := Map.zero S dot) u

theorem over_dot {v : Op dot} (h : Reduced v) : v=0 := by
  apply op_ext
  intro X x
  have t : x = dot.pt := rfl
  rw [t,h,eval_zero]

theorem off (h : Reduced u) : Cof.fst (f := Map.zero S dot) u = 0 :=
  over_dot (h.rest _)

theorem lower_zero : lower (0 : Op (sus S)) = 0 := Cof.snd_zero
theorem lower_add (u v : Op (sus S)) : lower (u+v) = lower u + lower v :=
  Cof.snd_add (f := Map.zero S dot) u v
theorem lower_diff (h : Reduced u) : lower (diff u) = diff (lower u) := by
  have g := Cof.snd_diff (f := Map.zero S dot) u
  rw [off h,rest_zero] at g
  exact add_left_cancel (g.trans (cancel _).symm)

theorem lower_dim (h : Degree (n+1) u) : Degree n (lower u) := Cof.snd_dim h
theorem lower_red (h : Reduced u) : Reduced (lower u) := Cof.snd_red h
theorem lower_cycle (h : Cycle (n+1) u) : Cycle n (lower u) :=
  ⟨lower_dim h.dim,lower_red h.red,by rw [← lower_diff h.red,h.closed,lower_zero]⟩

theorem lower_square (d : Degree (n+1) u) (h : Reduced u) (i : ℕ) :
    lower (square (n+1) i u) = square n i (lower u) := Cof.snd_square d (off h) _
theorem lower_prod (d : Degree (n+1) u) (h : Reduced v) :
    lower (mult 0 u v) = 0 := Cof.snd_cup d (off h)
theorem lower_mult (u : Op (sus S)) (h : Reduced v) (i : ℕ) :
    lower (mult (i+1) u v) = mult i (lower v) (lower u) := Cof.snd_mult (off h) _ _

theorem lower_map (f : Map S T) (v : Op (sus T)) :
    lower (rest (map f) v) = rest f (lower v) :=
  Cof.snd_induced (f := Map.zero S dot) (g := Map.zero T dot) (a := f) (c := ident dot) rfl v

theorem lower_adjunct (f : Map (sus S) T) (v : Op T) :
    lower (rest f v) = rest (adjunct f) (trace v) := by
  apply op_ext
  intro X x
  rw [lower,Cof.snd,Tent.eval_edge,eval_rest,eval_rest,eval_rest,eval_trace]; rfl

theorem exact_iff (h : Cycle (n+1+1) u) : cls u = 0 ↔ cls (lower u) = 0 := by
  rw [Cof.exact_iff (f := Map.zero S dot) h]
  constructor
  · rintro ⟨a,_,r,_,e⟩
    rwa [over_dot r,rest_zero,map_zero] at e
  intro e
  exact ⟨0,Degree.zero ..,Reduced.zero _,by rw [diff_zero,off h.red],
    by rw [rest_zero,map_zero]; exact e⟩

theorem lift_cycle (h : Cycle n x) :
    ∃ v : Op (sus S), Cycle (n+1) v ∧ lower v = x := by
  have e : rest (Map.zero S dot) (0 : Op dot) = diff x := h.closed.symm
  exact ⟨_,Cof.pair_cycle (Cycle.zero dot (n+1)) h.dim h.red e,
    Cof.snd_pair (Cycle.zero dot (n+1)) h.dim h.red e⟩

end Sus

end Barratt.Sym

end

/-! Iterated suspension and adjunction. The cone of the counit
will measure the failure of stable operations in the quadratic range. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i k d : ℕ}

def susp (S : Obj) : ℕ → Obj
  | 0 => S
  | k+1 => sus (susp S k)
def iterLoop : Obj → ℕ → Obj
  | T, 0 => T
  | T, k+1 => iterLoop (loop T) k

def suspMap (f : Map S T) : (k : ℕ) → Map (susp S k) (susp T k)
  | 0 => f
  | k+1 => Sus.map (suspMap f k)
def loopsMap : {S T : Obj} → Map S T → (k : ℕ) → Map (iterLoop S k) (iterLoop T k)
  | _, _, f, 0 => f
  | _, _, f, k+1 => loopsMap (loopMap f) k

theorem susp_comp (f : Map S T) (g : Map T U) (k : ℕ) :
    suspMap (f.then g) k = (suspMap f k).then (suspMap g k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [suspMap,ih,Sus.map_comp]; rfl
theorem loops_comp (f : Map S T) (g : Map T U) (k : ℕ) :
    loopsMap (f.then g) k = (loopsMap f k).then (loopsMap g k) := by
  induction k generalizing S T U with
  | zero => rfl
  | succ k ih => exact ih (loopMap f) (loopMap g)

def mate : {T : Obj} → (k : ℕ) → Map (susp S k) T → Map S (iterLoop T k)
  | _, 0, f => f
  | _, k+1, f => mate k (Sus.adjunct f)
def unmate : {T : Obj} → (k : ℕ) → Map S (iterLoop T k) → Map (susp S k) T
  | _, 0, f => f
  | T, k+1, f => Sus.assemble (unmate (T := loop T) k f)

theorem mate_unmate (k : ℕ) (f : Map S (iterLoop T k)) : mate k (unmate k f) = f := by
  induction k generalizing T with
  | zero => rfl
  | succ k ih =>
    rw [unmate,mate,Sus.adjunct_assemble]
    exact ih _
theorem unmate_mate (k : ℕ) (f : Map (susp S k) T) : unmate k (mate k f) = f := by
  induction k generalizing T with
  | zero => rfl
  | succ k ih => rw [mate,unmate,ih,Sus.assemble_adjunct]

theorem mate_post (f : Map (susp S k) T) (g : Map T U) :
    mate k (f.then g) = (mate k f).then (loopsMap g k) := by
  induction k generalizing T U with
  | zero => rfl
  | succ k ih => exact ih (Sus.adjunct f) (loopMap g)
theorem mate_pre (f : Map S T) (g : Map (susp T k) U) :
    mate k ((suspMap f k).then g) = f.then (mate k g) := by
  induction k generalizing U with
  | zero => rfl
  | succ k ih =>
    change mate k (Sus.adjunct ((Sus.map (suspMap f k)).then g)) =
      f.then (mate k (Sus.adjunct g))
    rw [Sus.compose_map,ih]

def counit (T : Obj) (k : ℕ) : Map (susp (iterLoop T k) k) T :=
  unmate k (ident _)

theorem counit_comp (f : Map (susp S k) T) :
    (suspMap (mate k f) k).then (counit T k) = f := by
  rw [← unmate_mate k ((suspMap _ _).then _),mate_pre,counit,mate_unmate]
  exact unmate_mate k f

theorem counit_nat (f : Map S T) (k : ℕ) :
    (counit S k).then f = (suspMap (loopsMap f k) k).then (counit T k) := by
  have t := counit_comp ((counit S k).then f)
  rw [mate_post,counit,mate_unmate] at t
  exact t.symm


end Barratt.Sym

end

/-! Iterated restriction and desuspension of cochains. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i k d : ℕ}

def des (S : Obj) : (k : ℕ) → Op (susp S k) → Op S
  | 0, u => u
  | k+1, u => des S k (Sus.lower u)

def iterate : {S : Obj} → (k : ℕ) → Op S → Op (iterLoop S k)
  | _, 0, u => u
  | _, k+1, u => iterate k (trace u)

variable {v w : Op (susp S k)} {u : Op T}

theorem des_zero (S : Obj) (k : ℕ) : des S k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact (congrArg (des S k) (Sus.lower_zero (S := susp S k))).trans ih

theorem des_add (v w : Op (susp S k)) :
    des S k (v+w) = des S k v + des S k w := by
  induction k with
  | zero => rfl
  | succ k ih => exact (congrArg (des S k) (Sus.lower_add v w)).trans (ih _ _)

theorem des_dim (h : Degree (n+k) v) : Degree n (des S k v) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (Sus.lower_dim h)

theorem des_red (h : Reduced v) : Reduced (des S k v) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (Sus.lower_red h)

theorem des_diff (h : Reduced v) : des S k (diff v) = diff (des S k v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change des S k (Sus.lower (diff v)) = diff (des S k (Sus.lower v))
    rw [Sus.lower_diff h,ih (Sus.lower_red h)]

theorem des_cycle (h : Cycle (n+k) v) : Cycle n (des S k v) :=
  ⟨des_dim h.dim,des_red h.red,by rw [← des_diff h.red,h.closed,des_zero]⟩

theorem des_square (d : Degree (n+k) v) (r : Reduced v) (i : ℕ) :
    des S k (square (n+k) i v) = square n i (des S k v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change des S k (Sus.lower (square (n+k+1) i v)) = square n i (des S k (Sus.lower v))
    exact (congrArg (des S k) (Sus.lower_square (n := n+k) d r i)).trans
      (ih (Sus.lower_dim d) (Sus.lower_red r))

theorem des_map (f : Map S T) (v : Op (susp T k)) :
    des S k (rest (suspMap f k) v) = rest f (des T k v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change des S k (Sus.lower (rest (Sus.map (suspMap f k)) v)) =
      rest f (des T k (Sus.lower v))
    rw [Sus.lower_map,ih]

theorem des_mate (f : Map (susp S k) T) (u : Op T) :
    des S k (rest f u) = rest (mate k f) (iterate k u) := by
  induction k generalizing T with
  | zero => rfl
  | succ k ih =>
    change des S k (Sus.lower (rest f u)) = rest (mate k (Sus.adjunct f)) (iterate k (trace u))
    rw [Sus.lower_adjunct,ih]

theorem des_counit (T : Obj) (k : ℕ) (u : Op T) :
    des (iterLoop T k) k (rest (counit T k) u) = iterate k u := by
  rw [des_mate,counit,mate_unmate,rest_id]

theorem des_exact (h : Cycle (n+k) v) (d : 0 < n) :
    cls v = 0 ↔ cls (des S k v) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Cycle (n+k+1) (S := sus (susp S k)) v at h
    have r := ih (Sus.lower_cycle h)
    have z : cls v = 0 ↔ cls (Sus.lower v) = 0 := by
      have g : Cycle ((n+k-1)+1+1) v := by rw [show n+k-1+1=n+k by omega]; exact h
      exact Sus.exact_iff g
    exact z.trans r

theorem des_surj {x : Op S} (h : Cycle n x) (k : ℕ) :
    ∃ v : Op (susp S k), Cycle (n+k) v ∧ des S k v = x := by
  induction k with
  | zero => exact ⟨x,h,rfl⟩
  | succ k ih =>
    obtain ⟨v,hv,ev⟩ := ih
    obtain ⟨z,hz,ez⟩ := Sus.lift_cycle hv
    exact ⟨z,hz,by rw [des,ez,ev]⟩


end Barratt.Sym

end
