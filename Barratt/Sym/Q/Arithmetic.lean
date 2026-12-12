import Barratt.Sym.Cof.Delta

/-! Additive induction on cochain pairs. The upper terms are the excess
squares, and the lower terms are products of classes on the loop object. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Q
variable {R : Op S → Op (loops S k) → Prop} {u v w : Op S}

structure Rule (S : Obj) (k d r : ℕ) (R : Op S → Op (loops S k) → Prop) : Prop where
  zero : R 0 0
  add : ∀ {x y x' y'}, R x y → R x' y' → R (x+x') (y+y')
  boundary : ∀ {b}, Degree (r+k) b → Reduced b → R (diff b) (slope k b)
  lower : ∀ {z}, Degree r z → Reduced z → cls z = 0 → R 0 z
  prod : ∀ {z}, Ordered (loops S k) d r z → R 0 z
  beta : ∀ {p j u}, d ≤ p → 0 < j → j ≤ k → 2*p+j = r+1 →
    Cycle (p+k) u → R (square (p+k) (p+j) u) 0

theorem Rule.left (a : Rule S k d r R) : AddClosed (fun z => R z 0) := by
  refine ⟨a.zero,?_⟩
  intro u v hu hv
  simpa only [add_zero] using a.add hu hv

theorem Rule.right (a : Rule S k d r R) : AddClosed (fun z => R 0 z) := by
  refine ⟨a.zero,?_⟩
  intro u v hu hv
  simpa only [add_zero] using a.add hu hv

theorem Rule.low_congr (a : Rule S k d r R) {y y' : Op (loops S k)}
    (h : R u y) (hy : Degree r y) (by' : Reduced y)
    (gy : Degree r y') (g' : Reduced y') (e : cls y = cls y') : R u y' := by
  have t := a.add h (a.lower (hy.add gy) (by'.add g') (by rw [map_add,e,add_self]))
  rwa [add_zero,← add_assoc,cancel,zero_add] at t

theorem Rule.kill (a : Rule S k d r R) (h : Degree (r+k) u) (b : Reduced u)
    (e : R 0 (slope k u)) : R (diff u) 0 := by
  have t := a.add (a.boundary h b) e
  rwa [add_zero,cancel] at t

theorem Rule.exterior (a : Rule S k d r R) (pd : 0 < d) (pk : 0 < k) :
    Exterior S (d+k) (r+k+1) (fun u => R u 0) := by
  refine ⟨a.left,?_,?_,?_⟩
  · intro p u hp e h
    obtain ⟨q,rfl⟩ : ∃ q, p = q+k := ⟨p-k,by omega⟩
    have H := a.beta (p := q) (j := k) (by omega) pk (le_refl _) (by omega) h
    rwa [square_eq (le_refl _),Nat.sub_self] at H
  · intro p q u v hp hq e h g
    have D : Degree (r+k) (mult 1 u v) :=
      (show p+q-1 = r+k by omega) ▸ h.dim.mult g.dim 1
    have Z : R 0 (slope k (mult 1 u v)) := by
      by_cases t : k = 1
      · subst k
        obtain ⟨i,rfl⟩ : ∃ i, p = i+1 := ⟨p-1,by omega⟩
        obtain ⟨j,rfl⟩ : ∃ j, q = j+1 := ⟨q-1,by omega⟩
        rcases slope_mult_last h.red g.red 1 with E|E <;> rw [E]
        · exact a.prod (Ordered.prod (h.slope (k := 1)) (g.slope (k := 1))
            (by omega) (by omega) (by omega))
        · exact a.prod (Ordered.prod (g.slope (k := 1)) (h.slope (k := 1))
            (by omega) (by omega) (by omega))
      · rw [slope_mult_zero h.dim h.red g.dim g.red (by omega) (by omega) (by omega)]
        exact a.zero
    have K := a.kill D (h.red.mult _ _) Z
    rwa [diff_mult_succ 0,h.closed,g.closed,zero_mult,mult_zero,add_zero,add_zero] at K
  · intro p q u v hp hq e h g z
    obtain ⟨i,rfl⟩ : ∃ i, p = i+1 := ⟨p-1,by omega⟩
    obtain ⟨w,hw,rw',ew⟩ := primitive h.dim h.red z
    have D : Degree (r+k) (mult 0 w v) := by
      rw [show r+k=i+q by omega]; exact hw.mult g.dim 0
    have K := a.kill D (rw'.mult _ _) (by
      rw [slope_mult_zero hw rw' g.dim g.red (by omega) (by omega) pk]; exact a.zero)
    rwa [diff_prod (hw.grade (i := 0) rfl) (g.dim.grade (i := 0) rfl),ew,g.closed,
      mult_zero,add_zero] at K

end Q

end Barratt.Sym

end

/-! Changing the representative of an excess square. For positive excess
the primitive can be chosen to restrict to an ordered product or zero. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Q
variable {R : Op S → Op (loops S k) → Prop} {u v w : Op S}

theorem beta_exact (hp : 0 < p) (hj : 0 < j) (hk : j ≤ k) (e : 2*p+j = r+1)
    (h : Cycle (p+k) u) (z : cls u = 0) :
    ∃ b, Degree (r+k) b ∧ Reduced b ∧ diff b = square (p+k) (p+j) u ∧ slope k b = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, p+k = i+1 := ⟨p+k-1,by omega⟩
  have H := h
  rw [hi] at H
  obtain ⟨w,hw,rw',ew⟩ := primitive H.dim H.red z
  by_cases t : j = k
  · subst j
    refine ⟨mult 0 w u,?_,rw'.mult _ _,?_,?_⟩
    · rw [show r+k = i+(p+k) by omega]; exact hw.mult h.dim 0
    · rw [square_eq (le_refl _),Nat.sub_self,
        diff_prod (hw.grade (i := 0) rfl) (h.dim.grade (i := 0) rfl),ew,h.closed,mult_zero,add_zero]
    · exact slope_mult_zero hw rw' h.dim h.red (by omega) (by omega) hj
  have l : p+j ≤ i := by omega
  refine ⟨corr i (p+j) w,?_,(rw'.square _ _).add (rw'.mult _ _),?_,?_⟩
  · rw [show r+k = i+(p+j) by omega]; exact corr_dim hw l
  · rw [corr_diff hw l,ew,hi]
  · rw [corr,square_eq l,slope_add,ew,
      slope_mult_zero hw rw' hw rw' (by omega) (by omega) (by omega),
      slope_mult_zero hw rw' h.dim h.red (by omega) (by omega) (by omega),zero_add]

theorem beta_defect (hd : d ≤ p) (hj : 0 < j) (hk : j ≤ k) (e : 2*p+j = r+1)
    (h : Cycle (p+k) u) (g : Cycle (p+k) v) :
    ∃ b, Degree (r+k) b ∧ Reduced b ∧ diff b =
      square (p+k) (p+j) (u+v) + (square (p+k) (p+j) u + square (p+k) (p+j) v) ∧
      Ordered (loops S k) d r (slope k b) := by
  refine ⟨mult (k-j+1) u v,?_,h.red.mult _ _,?_,?_⟩
  · rw [show r+k=p+k+(p+k)-(k-j+1) by omega]; exact h.dim.mult g.dim _
  · have l : p+j ≤ p+k := by omega
    rw [diff_mult_succ,h.closed,g.closed,mult_zero,zero_mult,add_zero,add_zero,
      square_eq l,square_eq l,square_eq l,show p+k-(p+j)=k-j by omega,
      mult_add,mult_right_add,mult_right_add]
    funext i z; simp only [Pi.add_apply]; grind
  · by_cases t : j = 1
    · subst j
      rw [show k-1+1 = k by omega]
      rcases slope_mult_last h.red g.red k with E|E <;> rw [E]
      · exact Ordered.prod h.slope g.slope hd hd (by omega)
      · exact Ordered.prod g.slope h.slope hd hd (by omega)
    rw [slope_mult_zero h.dim h.red g.dim g.red (by omega) (by omega) (by omega)]
    exact (Ordered.closed _ _ _).zero

theorem beta_congr (pd : 0 < d) (hd : d ≤ p) (hj : 0 < j) (hk : j ≤ k) (e : 2*p+j = r+1)
    (h : Cycle (p+k) u) (g : Cycle (p+k) v) (z : cls u = cls v) :
    ∃ b, Degree (r+k) b ∧ Reduced b ∧
      diff b = square (p+k) (p+j) u + square (p+k) (p+j) v ∧
      Ordered (loops S k) d r (slope k b) := by
  obtain ⟨a,ha,ra,ea,za⟩ := beta_exact (by omega : 0 < p) hj hk e (h.add g)
    (by rw [map_add,z,add_self])
  obtain ⟨b,hb,rb,eb,zb⟩ := beta_defect hd hj hk e h g
  exact ⟨a+b,ha.add hb,ra.add rb,by rw [diff_add,ea,eb,← add_assoc,cancel,zero_add],
    by rw [slope_add,za,zero_add]; exact zb⟩

end Q

end Barratt.Sym

end

/-! Lifting the generators one stage up the tower. The upper coordinate
is kept primitive for the subsequent ordered-product calculation. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Q
variable {R : Op S → Op (loops S k) → Prop} {u v w : Op S}

variable {A : Op S → Op (loops S (k+1)) → Prop}

def through (a : Law S) (k r : ℕ) (A : Op S → Op (loops S (k+1)) → Prop)
    (z : Op (L S)) (y : Op (loops (L S) k)) :=
  ∃ x w, Cycle (r+(k+1)+1) x ∧ cls (a.cop x) = 0 ∧ Degree (r+k) w ∧ Reduced w ∧
    diff w = z + flow x ∧ A x (y + slope k w)

theorem through_base (a : Law S) (r : ℕ) {y : Op (loops (L S) k)} (h : A 0 y) :
    through a k r A 0 y := by
  refine ⟨0,0,Cycle.zero _ _,?_,Degree.zero _ _,Reduced.zero _,?_,?_⟩
  · simp [Law.cop]
  · rw [diff_zero,flow_zero,add_zero]
  · rwa [slope_zero,add_zero]

theorem Rule.through (a : Stages S (k+1) d) (t : Rule S (k+1) d r A)
    (pd : 0 < d) (l : r < 3*d) : Rule (L S) k d r (Q.through a.law k r A) := by
  constructor
  · exact through_base _ _ t.zero
  · rintro z y z' y' ⟨x,w,hx,cx,hw,rw',dw,g⟩ ⟨x',w',hx',cx',hw',rw'',dw',g'⟩
    refine ⟨x+x',w+w',hx.add hx',?_,hw.add hw',rw'.add rw'',?_,?_⟩
    · rw [Law.cop_add,map_add,cx,cx',add_zero]
    · rw [diff_add,dw,dw',flow_add]; abel
    · rw [slope_add,add_add_add_comm]; exact t.add g g'
  · intro b h g
    refine ⟨0,b,Cycle.zero _ _,?_,h,g,?_,?_⟩
    · simp [Law.cop]
    · rw [flow_zero,add_zero]
    · rw [cancel]; exact t.zero
  · intro z h g e
    exact through_base _ _ (t.lower h g e)
  · intro z h
    exact through_base _ _ (t.prod h)
  · intro p j v hp hj hk e h
    obtain ⟨x,hx,ex⟩ := a.single h (by omega)
    obtain ⟨w,hw,rw',dw,gw⟩ := beta_congr pd hp hj hk e h hx.flow ex
    have H := hx.square (p+j)
    rw [show p+k+1+(p+j)=r+(k+1)+1 by omega] at H
    refine ⟨_,w,H,?_,hw,rw',?_,?_⟩
    · exact a.law.cop_square hx (a.law.cop_low a.clean a.finite a.starts hx (by omega)) _
    · rw [flow_square hx.dim hx.red,dw]
    · have hβ := t.beta (p := p) (j := j) hp hj (by omega) e hx
      have hw'' := t.prod gw
      rw [zero_add]
      have q := t.add hβ hw''
      rw [add_zero,zero_add] at q; exact q

end Q

end Barratt.Sym

end

/-! Quadratic generation in an iterated tower. No convergence or comparison
with spectra is assumed. The proof uses the one-step calculation at each stage. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Q
variable {R : Op S → Op (loops S k) → Prop} {u v w : Op S}

variable {A : Op S → Op (loops S (k+1)) → Prop} {x : Op S}

theorem residual (a : Stages S (k+1) d) (t : Rule S (k+1) d r A)
    (pd : 0 < d) (l : r < 3*d) (h : Cycle (r+(k+1)+1) x)
    (g : cls (a.law.cop x) = 0 ∨ r+(k+1)+1 < 2*(d+(k+1)))
    {w : Op (L S)} (hw : Degree (r+k) w) (bw : Reduced w) (e : flow x = diff w) :
    A x (slope k w) := by
  obtain ⟨z,b,hz,_,_,hb,rb,eb,zb⟩ :=
    Cech.decompose (r := r+k) a.law a.finite.L a.after.starts a.onto h hw bw e (by omega)
      (Ordered S (d+(k+1)) (r+(k+1)+1)) (Ordered.closed ..).zero
      (fun _ _ => (Ordered.closed ..).add)
      (fun _ _ hu hv he _ _ u v => Ordered.prod u v (by omega) (by omega) (by omega))
  have hz' : A z 0 := by
    rcases g with g|g
    · have eq : cls x = cls z := eq_cls.mpr ⟨_,eb⟩
      have ez : cls (a.law.cop z) = 0 := (a.law.cop_congr eq).symm.trans g
      exact hz.primitive a.clean a.finite a.starts a.law (by omega) ez (t.exterior pd (by omega))
    · rw [hz.vanish g]; exact t.zero
  have H := t.add (t.boundary hb rb) hz'
  rw [eb,add_assoc,cancel,add_zero,add_zero,slope_succ] at H
  have D : Degree r (slope k (flow b)) := hb.flow.slope
  exact t.low_congr H D (rb.flow.slope _) hw.slope (bw.slope _)
    (slope_congr bw rb.flow zb k).symm

theorem generate (a : Stages S k d) (t : Rule S k d r R)
    (pd : 0 < d) (pk : 0 < k) (l : r < 3*d) (h : Cycle (r+k+1) x)
    (g : cls (a.law.cop x) = 0 ∨ r+k+1 < 2*(d+k))
    {y : Op (loops S k)} (hy : Degree r y) (by' : Reduced y) (e : slope k x = diff y) :
    R x y := by
  induction k generalizing S with
  | zero => omega
  | succ k ih =>
    rw [slope_succ] at e
    by_cases q : k = 0
    · subst k
      exact residual a t pd l h g (w := y) hy by' e
    have H := ih a.after (t.through a pd l) (by omega) h.flow
      (Or.inl (a.law.cop_flow a.clean a.finite a.starts (by omega) h)) hy by' e
    obtain ⟨x',w,h',cx',hw,rw',dw,j⟩ := H
    have gw : cls (a.law.cop (x+x')) = 0 ∨ r+(k+1)+1 < 2*(d+(k+1)) := by
      rcases g with p|p
      · exact Or.inl (by rw [Law.cop_add,map_add,p,cx',add_zero])
      · exact Or.inr p
    have z := residual a t pd l (h.add h') gw hw rw' (by rw [flow_add,dw])
    have Z := t.add z j
    rw [add_assoc,cancel,add_zero] at Z
    have E (q t : Op (loops S (k+1))) : q + (t+q) = t := by
      rw [add_comm q (t+q),add_assoc t q q,cancel,add_zero]
    exact (congrArg (R x) (E (slope k w) y)).mp Z

theorem stable_generate (a : Stages S k d) (t : Rule S k d r R)
    (pd : 0 < d) (pk : 0 < k) (l : r < 3*d) (b : r+1 < 2*d+k) (h : Cycle (r+k+1) x)
    {y : Op (loops S k)} (hy : Degree r y) (ry : Reduced y) (e : slope k x = diff y) :
    R x y := generate a t pd pk l h (Or.inr (by omega)) hy ry e

end Q

end Barratt.Sym

end

/-! Quadratic classes, restrictions, and excess-square generators. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Q
open Steen.Space
variable {u v w : Op S} {x y : Op (loops S k)}

abbrev space (S : Obj) (k : ℕ) := Cof.obj (epsilon S k)

abbrev proj (S : Obj) (k : ℕ) := res (Cof.base (epsilon S k))

abbrev down (S : Obj) (k r : ℕ) := Cof.delta (epsilon S k) r

def induced (k : ℕ) (f : Map S T) : Map (space S k) (space T k) :=
  Cof.induced (epsilon_nat f k)

abbrev act (k : ℕ) (f : Map S T) := res (induced k f)

theorem proj_act (k : ℕ) (f : Map S T) (z : Classes (space T k)) :
    proj S k (act k f z) = res f (proj T k z) := by
  obtain ⟨u,rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (differential _)) z
  rfl

theorem act_mem (f : Map S T) {z : Classes (space T k)} (h : z ∈ group (space T k) m) :
    act k f z ∈ group (space S k) m := by
  obtain ⟨u,h,rfl⟩ := h
  exact (h.rest _).mem

theorem act_down (f : Map S T) (p : 0 < r)
    {z : Classes (loops T k)} (h : z ∈ group (loops T k) r) :
    act k f (down T k r z) = down S k r (res (within f k) z) :=
  Cof.delta_nat (epsilon_nat f k) p h

theorem act_sq (f : Map S T) {z : Classes (space T k)}
    (h : z ∈ group (space T k) m) (i : ℕ) :
    act k f (op (space T k) m i z) = op (space S k) m i (act k f z) := by
  obtain ⟨u,h,rfl⟩ := h
  rw [op_cycle h,act,res_cls,res_cls,op_cycle (h.rest _),rest_square]

def beta (k p j : ℕ) (u : Op S) : Classes (space S k) := by
  classical
  exact if h : ∃ z, Cof.Rep (epsilon S k) (2*p+j-1) (square (p+k) (p+j) u) 0 z
    then h.choose else 0

theorem beta_rep (_hp : 0 < p) (hj : 0 < j) (e : 2*p+j = r+1) (h : Cycle (p+k) u) :
    Cof.Rep (epsilon S k) r (square (p+k) (p+j) u) 0 (beta k p j u) := by
  have E : Cycle (2*p+j-1+k+1) (square (p+k) (p+j) u) := by
    rw [show 2*p+j-1+k+1=p+k+(p+j) by omega]; exact h.square _
  have g : Cof.pull (epsilon S k) (square (p+k) (p+j) u) = diff 0 := by
    change slope k _ = _
    rw [slope_square h.dim h.red,Adem.unstable (by omega),diff_zero]
  have z := Cof.rep_exists (epsilon S k) E (Degree.zero _ _) (Reduced.zero _) g
  rw [beta,dif_pos z,show r=2*p+j-1 by omega]; exact z.choose_spec

theorem beta_mem (hp : 0 < p) (hj : 0 < j) (e : 2*p+j = r+1) (h : Cycle (p+k) u) :
    beta k p j u ∈ group (space S k) (r+k+1) := (beta_rep hp hj e h).mem

theorem proj_beta (hp : 0 < p) (hj : 0 < j) (h : Cycle (p+k) u) :
    proj S k (beta k p j u) = cls (square (p+k) (p+j) u) :=
  (beta_rep hp hj (r := 2*p+j-1) (by omega) h).base_class

theorem act_beta (f : Map T S) (hp : 0 < p) (hj : 0 < j) (h : Cycle (p+k) u) :
    act k f (beta k p j u) = beta k p j (rest f u) := by
  have e : 2*p+j = 2*p+j-1+1 := by omega
  exact ((beta_rep hp hj e h).nat (epsilon_nat f k)).eq
    (beta_rep hp hj e (h.rest f)) (by omega) (rest_square ..) rfl

theorem beta_zero (S : Obj) (k : ℕ) (hp : 0 < p) (hj : 0 < j) :
    beta k p j (0 : Op S) = 0 :=
  (beta_rep hp hj (r := 2*p+j-1) (by omega) (Cycle.zero S (p+k))).eq (Cof.Rep.zero _ _)
    (by omega) (Adem.square_zero ..) rfl

end Q

end Barratt.Sym

end

/-! The precise failure of additivity at excess one. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Q
open Steen.Space
variable {u v w : Op S} {x y : Op (loops S k)}

theorem beta_vanish (hp : 0 < p) (hj : 0 < j) (hk : j ≤ k) (h : Cycle (p+k) u)
    (e : cls u = 0) : beta k p j u = 0 := by
  have E : 2*p+j = 2*p+j-1+1 := by omega
  obtain ⟨b,hb,rb,eb,zb⟩ := beta_exact hp hj hk E h e
  exact ((beta_rep hp hj E h).exact_iff (by omega)).mpr ⟨b,hb,rb,eb,by
    change cls (0 : Op (loops S k)) = cls (slope k b)
    rw [zb]⟩

theorem beta_sum (hp : 0 < p) (hj : 0 < j) (hk : j ≤ k)
    (h : Cycle (p+k) u) (g : Cycle (p+k) v) :
    beta k p j (u+v) + (beta k p j u + beta k p j v) =
      down S k (2*p+j-1) (cls (slope k (mult (k-j+1) u v))) := by
  let r := 2*p+j-1
  have E : 2*p+j = r+1 := by dsimp [r]; omega
  have d : Degree (r+k) (mult (k-j+1) u v) := by
    rw [show r+k=p+k+(p+k)-(k-j+1) by omega]; exact h.dim.mult g.dim _
  have B := (beta_rep hp hj E (h.add g)).add ((beta_rep hp hj E h).add (beta_rep hp hj E g))
  have D := Cof.Rep.boundary (epsilon S k) (by omega : 0 < r) d (h.red.mult _ _)
  have Z : diff (mult (k-j+1) u v) =
      square (p+k) (p+j) (u+v) + (square (p+k) (p+j) u + square (p+k) (p+j) v) := by
    have l : p+j ≤ p+k := by omega
    rw [diff_mult_succ,h.closed,g.closed,mult_zero,zero_mult,add_zero,add_zero,
      square_eq l,square_eq l,square_eq l,show p+k-(p+j)=k-j by omega,
      mult_add,mult_right_add,mult_right_add]
    funext i z; simp only [Pi.add_apply]; grind
  have t := B.add D
  rw [← Z,cancel,zero_add,zero_add,zero_add,add_zero] at t
  exact (t.delta (by omega)).symm

theorem beta_add (hp : 0 < p) (hj : 1 < j) (hk : j ≤ k)
    (h : Cycle (p+k) u) (g : Cycle (p+k) v) :
    beta k p j (u+v) = beta k p j u + beta k p j v := by
  have z := beta_sum hp (by omega : 0 < j) hk h g
  rw [slope_mult_zero h.dim h.red g.dim g.red (by omega) (by omega) (by omega),
    map_zero,map_zero,rev_add] at z
  exact z

theorem beta_one (hp : 0 < p) (hk : 0 < k) (h : Cycle (p+k) u) (g : Cycle (p+k) v) :
    beta k p 1 (u+v) + (beta k p 1 u + beta k p 1 v) =
      down S k (2*p) (cls (mult 0 (slope k u) (slope k v))) := by
  rw [beta_sum hp (by decide : 0 < 1) hk h g,show k-1+1 = k by omega]
  rcases slope_mult_last h.red g.red k with e|e
  · rw [e]; rfl
  · rw [e,g.slope.commute h.slope]; rfl

theorem clean_loops (S : Obj) (k : ℕ) (h : Table.Clean S) : Table.Clean (loops S k) := by
  induction k generalizing S with
  | zero => exact h
  | succ k ih => exact ih _ (clean_L S)

theorem beta_well (hp : 0 < p) (hj : 0 < j) (hk : j ≤ k)
    (h : Cycle (p+k) u) (g : Cycle (p+k) v) (e : cls u = cls v) :
    beta k p j u = beta k p j v := by
  have z := beta_vanish hp hj hk (h.add g) (by rw [map_add,e,add_self])
  by_cases q : j = 1
  · subst j
    have t := beta_one hp hk h g
    have t' : cls (mult 0 (slope k u) (slope k v)) = cls (mult 0 (slope k v) (slope k v)) :=
      h.slope.change_left (by cases k with
        | zero => omega
        | succ k => exact clean_loops (L S) k (clean_L S)) g.slope g.slope
        (slope_congr h.red g.red e k)
    have D := Cof.delta_pull (epsilon S k) (by omega : 0 < 2*p)
      (show Cycle (2*p+k) (square (p+k) p v) by
        rw [show 2*p+k=p+k+p by omega]; exact g.square p)
    change down S k (2*p) (cls (slope k (square (p+k) p v))) = 0 at D
    rw [slope_square g.dim g.red,square_eq (le_refl p),Nat.sub_self] at D
    rw [z,zero_add,t',D,rev_add] at t
    exact t
  rw [beta_add hp (by omega) hk h g,rev_add] at z
  exact z

end Q

end Barratt.Sym

end
