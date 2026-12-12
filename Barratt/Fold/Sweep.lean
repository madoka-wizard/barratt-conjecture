import Barratt.Fold.Motion

/-! Sliding a path past its source can have a nontrivial defect.
Three independent directions force this defect to square to one. -/
noncomputable section
namespace Barratt.Fold

open scoped unitInterval

variable {V : Type} [TopologicalSpace V] {a b c d : V} (m : C(V × V,V))

def Rel (m : C(V × V,V)) (p : Path a b) (c : V) := ∀ t, m (p t,c) = m (c,p t)

def swap (p : Path a b) (e : m (a,b) = m (b,a)) : Aut (m (a,a)) :=
  delta (p.map (row m a).continuous) (p.map (col m a).continuous) e

theorem pair (p : Path a b) (q : Path a c)
    (e : m (a,c) = m (c,a)) (f : m (b,c) = m (c,b)) (h : Rel m p c) :
    delta (diag m p q) (diag m q p) f = swap m q e := by
  rw [delta_congr _ (second m p q) (first m q p)]
  exact delta_tail _ _ _ _ e f h

theorem pair_rev (p : Path a b) (q : Path a c)
    (e : m (a,b) = m (b,a)) (f : m (a,c) = m (c,a)) (h : Rel m p c) (k : Rel m q b) :
    swap m p e = (swap m q f)⁻¹ := by
  have E : m (b,c) = m (c,b) := by simpa using h 1
  rw [← pair m q p e E.symm k,delta_rev _ _ E,pair m p q f E h]

theorem square (p : Path a b) (q : Path a c) (r : Path a d)
    (e : m (a,b) = m (b,a)) (f : m (a,c) = m (c,a)) (g : m (a,d) = m (d,a))
    (pc : Rel m p c) (pb : Rel m q b) (pd : Rel m p d) (rb : Rel m r b)
    (qd : Rel m q d) (rc : Rel m r c) :
    swap m p e * swap m p e = 1 := by
  have x := pair_rev m p q e f pc pb
  have y := pair_rev m p r e g pd rb
  have z := pair_rev m q r f g qd rc
  rw [z,inv_inv] at x
  exact (congrArg₂ (·*·) y x).trans (inv_mul_cancel _)

end Barratt.Fold

end

/-! Sliding a path past its doubled source. -/
noncomputable section
namespace Barratt.Fold

open scoped unitInterval

variable {A : Based} [LocallyCompactSpace A.carrier] {a b c d : End A}
local infixr:72 " ◇ " => product

theorem swap_comm (p : Path a b) (e : a ◇ b = b ◇ a)
    (ac : a ◇ c = c ◇ a) (pc : Rel (op A) p c) :
    Rel (op A) ((p.map (row (op A) a).continuous).trans
      ((p.map (col (op A) a).continuous).symm.cast e rfl)) c := by
  intro t
  have E (u : I) : p u ◇ c = c ◇ p u := pc u
  rw [Path.trans_apply]
  split
  · rename_i h
    let u : I := ⟨2*t.val,by constructor <;> linarith [t.property.1]⟩
    change a ◇ p u ◇ c = (c ◇ a) ◇ p u
    rw [E,← ac]
    rfl
  · rename_i h
    let u := unitInterval.symm ⟨2*t.val-1,by constructor <;> linarith [t.property.2]⟩
    change p u ◇ a ◇ c = (c ◇ p u) ◇ a
    rw [ac,← E]
    rfl

theorem slide_loop (p : Path (a ◇ a) (a ◇ a)) (r : Path a c)
    (h : Rel (op A) p c) (hc : Central (a ◇ a ◇ a)) :
    cl (p.map (col (op A) a).continuous) = cl (p.map (row (op A) a).continuous) := by
  have E : (a ◇ a) ◇ c = c ◇ a ◇ a := by
    have H := h 1
    rw [p.target] at H
    exact H
  let tmpL := p.map (col (op A) a).continuous
  let L : Path (a ◇ a ◇ a) (a ◇ a ◇ a) := tmpL
  let tmpR := p.map (row (op A) a).continuous
  let R : Path (a ◇ a ◇ a) (a ◇ a ◇ a) := tmpR
  let tmpU := r.map (row (op A) (a ◇ a)).continuous
  let U : Path (a ◇ a ◇ a) ((a ◇ a) ◇ c) := tmpU
  let tmpV := r.map (col (op A) (a ◇ a)).continuous
  let V : Path (a ◇ a ◇ a) (c ◇ a ◇ a) := tmpV
  have k : cl L * delta U V E * (cl R)⁻¹ = delta U V E := by
    have k₁ := delta_congr E (first (op A) p r) (second (op A) r p)
    have k₂ := delta_congr E (second (op A) p r) (first (op A) r p)
    exact (delta_head L R U V E).symm.trans (k₁.symm.trans (k₂.trans
      (delta_tail U V _ _ E E h)))
  have P : Commute (cl L) (delta U V E) := hc L (U.trans (V.symm.cast E rfl))
  have hh : delta U V E * cl L = delta U V E * cl R :=
    P.eq.symm.trans (mul_inv_eq_iff_eq_mul.mp k)
  have endeq : cl L = cl R := mul_left_cancel hh
  exact endeq

theorem whisker_swap (p : Path a b) (r : Path a c) (e : a ◇ b = b ◇ a)
    (ac : a ◇ c = c ◇ a) (pc : Rel (op A) p c) (hc : Central (a ◇ a ◇ a)) :
    along (col (op A) a) _ (swap (op A) p e) =
      along (row (op A) a) _ (swap (op A) p e) :=
  slide_loop _ r (swap_comm p e ac pc) hc

theorem slide_double (p : Path a b) (r : Path a c) (e : a ◇ b = b ◇ a)
    (ac : a ◇ c = c ◇ a) (pc : Rel (op A) p c) (hc : Central (a ◇ a ◇ a))
    (h : swap (op A) p e * swap (op A) p e = 1) (f : (a ◇ a) ◇ b = b ◇ a ◇ a) :
    (p.map (row (op A) (a ◇ a)).continuous).Homotopic
      ((p.map (col (op A) (a ◇ a)).continuous).cast rfl f) := by
  let w := swap (op A) p e
  let m : Aut (a ◇ a) →* Aut (a ◇ a ◇ a) := along (row (op A) a) _
  let n : Aut (a ◇ a) →* Aut (a ◇ a ◇ a) := along (col (op A) a) _
  have d : m w * n w = 1 := by
    have E : n w = m w := whisker_swap p r e ac pc hc
    exact (congrArg (fun z => m w * z) E).trans
      ((map_mul m w w).symm.trans ((congrArg m h).trans (map_one m)))
  let u : Path (a ◇ a) (a ◇ b) := p.map (row (op A) a).continuous
  let v : Path (a ◇ a) (b ◇ a) := p.map (col (op A) a).continuous
  let tmpL := u.map (row (op A) a).continuous
  let L : Path (a ◇ a ◇ a) (a ◇ a ◇ b) := tmpL
  let M : Path (a ◇ a ◇ a) (a ◇ b ◇ a) := v.map (row (op A) a).continuous
  let tmpR := v.map (col (op A) a).continuous
  let R : Path (a ◇ a ◇ a) (b ◇ a ◇ a) := tmpR
  have E : a ◇ a ◇ b = a ◇ b ◇ a := congrArg (row (op A) a) e
  have G : a ◇ b ◇ a = b ◇ a ◇ a := congrArg (col (op A) a) e
  have x : m w = delta L M E := along_delta (row (op A) a) u v e
  have y : n w = delta M R G := along_delta (col (op A) a) u v e
  apply (delta_one _ _ f).mp
  exact (delta_chain L M R E G).symm.trans ((congrArg₂ (·*·) x y).symm.trans d)

end Barratt.Fold

end

/-! Passing a square of degree two maps through a second such square. -/
noncomputable section
namespace Barratt.Fold

open scoped unitInterval
variable {A : Based} [LocallyCompactSpace A.carrier] {a b c d : End A}
local infixr:72 " ◇ " => product

/-- A deformation from F to G and a square comparing the composites
with F in either order. The square is stationary on its two end faces. -/
structure Coherent (F G : End A) where
  path : Path F G
  K : C(I × I,End A)
  left (t : I) : K (t,0) = F ◇ path t
  right (t : I) : K (t,1) = path t ◇ F
  fixed (t s : I) : t = 0 ∨ t = 1 → K (t,s) = F ◇ path t

theorem sq_comm (e : a ◇ b = b ◇ a) : (a ◇ a) ◇ b = b ◇ a ◇ a := by
  change a ◇ (a ◇ b) = _
  rw [e]
  change (a ◇ b) ◇ a = _
  rw [e]
  rfl

theorem coherent_sq (p : Path a b) (q : Path a c) (r : Path a d)
    (pc : Rel (op A) p c) (qb : Rel (op A) q b) (pd : Rel (op A) p d)
    (rb : Rel (op A) r b) (qd : Rel (op A) q d) (rc : Rel (op A) r c)
    (hc : Central (a ◇ a ◇ a)) :
    Nonempty (Coherent (a ◇ a) (b ◇ b)) := by
  have E : a ◇ b = b ◇ a := by simpa [product] using qb 0
  have U : a ◇ c = c ◇ a := by simpa [product] using pc 0
  have W : a ◇ d = d ◇ a := by simpa [product] using pd 0
  obtain ⟨H⟩ := slide_double p q E U pc hc
    (square (op A) p q r E U W pc qb pd rb qd rc) (sq_comm E)
  let F := a ◇ a
  have h₀ (t : I) : H (0,t) = F ◇ p t := H.apply_zero t
  have h₁ (t : I) : H (1,t) = p t ◇ F := H.apply_one t
  have he (t s : I) (ht : t = 0 ∨ t = 1) : H (s,t) = F ◇ p t := H.eq_fst s ht
  let L : C(I × I,End A) := ⟨fun z => op A (H (z.2,z.1),p z.1),by fun_prop⟩
  let R : C(I × I,End A) := ⟨fun z => op A (p z.1,H (z.2,z.1)),by fun_prop⟩
  have seam (t : I) : L (t,1) = R (t,0) := by
    change H (1,t) ◇ p t = p t ◇ H (0,t)
    rw [h₁,h₀]
    rfl
  refine ⟨⟨diag (op A) p p,Collar.join L R seam,?_,?_,?_⟩⟩
  · intro t
    rw [Collar.join_zero]
    change H (0,t) ◇ p t = F ◇ p t ◇ p t
    rw [h₀]; rfl
  · intro t
    rw [Collar.join_one]
    change p t ◇ H (1,t) = (p t ◇ p t) ◇ F
    rw [h₁]; rfl
  · intro t s ht
    have comm : p t ◇ F = F ◇ p t := (h₁ t).symm.trans (he t 1 ht)
    have l (u : I) : L (t,u) = F ◇ p t ◇ p t := by
      change H (u,t) ◇ p t = F ◇ p t ◇ p t
      rw [he t u ht]; rfl
    have g (u : I) : R (t,u) = F ◇ p t ◇ p t := by
      change p t ◇ H (u,t) = F ◇ p t ◇ p t
      rw [he t u ht]
      change (p t ◇ F) ◇ p t = F ◇ p t ◇ p t
      rw [comm]; rfl
    simp only [Collar.join,ContinuousMap.coe_mk]
    split
    · exact l _
    · exact g _

end Barratt.Fold

end

/-! The two fourth powers and the three motions giving coherence. -/
noncomputable section
namespace Barratt.Fold

open scoped unitInterval
open Slot Function
attribute [local instance] V_t2 V_compact Samelson.A_compact Samelson.A_t2

variable {i j k : Axis}

def firstHalf (e : i ≠ j) : Path (double i) (motion i j e 1) :=
  ⟨motion i j e,motion_start _ _ _,rfl⟩

def turn (e : i ≠ j) : Path (double i) (double j) :=
  (firstHalf e).trans ((firstHalf e.symm).symm.cast (motion_end i j e) rfl)

theorem motion_rel (e : i ≠ j) (hi : k ≠ i) (hj : k ≠ j) (s : I) :
    product (motion i j e s) (double k) = product (double k) (motion i j e s) := by
  apply hom_chart
  intro t x
  change (motion i j e s).val ((double k).val (chart (t,x))) =
    (double k).val ((motion i j e s).val (chart (t,x)))
  rw [double_eval,motion_eval,motion_eval,double_eval,move_comm _ _ _ hi hj]

theorem turn_rel (e : i ≠ j) (hi : k ≠ i) (hj : k ≠ j) :
    Rel (op SigmaA) (turn e) (double k) := by
  intro t
  rw [turn,Path.trans_apply]
  split
  · exact motion_rel e hi hj _
  · exact motion_rel e.symm hj hi _

/-- Fourth power on the circle. -/
def F : End SigmaA := product (double none) (double none)

/-- Two successive doublings of the outermost suspension parameter. -/
def G : End SigmaA := product (double (some 0)) (double (some 0))

theorem double_square (i : Axis) (t : Times) (x : HP2.carrier) :
    (product (double i) (double i)).val (chart (t,x)) =
      chart (update t i (fold (fold (t i))),x) := by
  change (double i).val ((double i).val (chart (t,x))) = _
  rw [double_eval,double_eval]
  simp only [twice,update_self,update_idem]

theorem F_wrap (z : Circle) (a : Stage) :
    F.val (wrap S1 (z,a)) = wrap S1 (z^4,a) := by
  obtain ⟨s,rfl⟩ := Chart.circle_surjective z
  have E := double_square none (times s a.1) a.2
  have h (u : I) : rest19 (update (times s a.1) none u) = a.1 := by
    funext j
    rw [rest19,update_of_ne (by simp)]
    rfl
  refine E.trans ?_
  simp only [chart,ContinuousMap.coe_mk,update_self,circle_four,h]
  rfl

theorem G_wrap (z : Circle) (a : Stage) :
    G.val (wrap S1 (z,a)) = wrap S1 (z,update a.1 0 (fold (fold (a.1 0))),a.2) := by
  obtain ⟨s,rfl⟩ := Chart.circle_surjective z
  have h (u : I) : rest19 (update (times s a.1) (some 0) u) = update a.1 0 u := by
    funext j
    by_cases hj : j = 0
    · subst j; simp [rest19]
    · rw [rest19,update_of_ne (by simpa using hj),update_of_ne hj]
      rfl
  refine (double_square (some 0) (times s a.1) a.2).trans ?_
  simp only [chart,ContinuousMap.coe_mk,update_of_ne (show (none : Axis) ≠ some 0 by decide),h]
  rfl

theorem coherent : Nonempty (Coherent F G) := by
  let p : none ≠ (some 0 : Axis) := by decide
  let q : none ≠ (some 1 : Axis) := by decide
  let r : none ≠ (some 2 : Axis) := by decide
  apply coherent_sq (turn p) (turn q) (turn r)
  · exact turn_rel _ (by decide) (by decide)
  · exact turn_rel _ (by decide) (by decide)
  · exact turn_rel _ (by decide) (by decide)
  · exact turn_rel _ (by decide) (by decide)
  · exact turn_rel _ (by decide) (by decide)
  · exact turn_rel _ (by decide) (by decide)
  · exact central (A := A) (B := SigmaA) _

end Barratt.Fold

end

/-! Mapping cone coordinates on X. Every point is either in the image
of the bottom copy or on a cone segment. -/
noncomputable section
namespace Barratt.Fold

open scoped unitInterval
open Slot

theorem circle_compact : CompactSpace S1.carrier := inferInstanceAs (CompactSpace Circle)
theorem circle_t2 : T2Space S1.carrier := inferInstanceAs (T2Space Circle)
attribute [local instance] V_t2 V_compact X_t2 X_compact HP2_compact HP2_t2
  circle_compact circle_t2

def disk : C(I × S1.carrier,Moore2.carrier) :=
  ⟨fun z => Quot.mk ConeRel (.inr z),continuous_quot_mk.comp continuous_inr⟩

theorem disk_base (s : I) : disk (s,S1.pt) = Moore2.pt := Quot.sound (.base s)
theorem disk_zero (z : Circle) : disk (0,z) = bottom.f (z^4) := Quot.sound (.attach z)
theorem disk_one (z : Circle) : disk (1,z) = Moore2.pt := Quot.sound (.tip z)

def movie (B : Based) : Based := ⟨C(I,B.carrier),ContinuousMap.const _ B.pt⟩

def trace : C((S1.carrier × Stage) × I,X.carrier) :=
  ⟨fun z => wrap Moore2 (disk (z.2,z.1.1),z.1.2),by fun_prop⟩

theorem trace_base (z : S1.carrier × Stage) (h : wrap S1 z = SigmaA.pt) :
    trace.curry z = (movie X).pt := by
  rcases z with ⟨x,a⟩
  apply ContinuousMap.ext
  intro t
  change wrap Moore2 (disk (t,x),a) = (expand Moore2).pt
  rcases (wrap_zero _ _ _).mp h with rfl|e
  · rw [disk_base,wrap_base]
  · exact wrap_ext _ _ _ e

def topMap : SigmaA.Map (movie X) :=
  (wrap_collapse S1).descendMap (D := SigmaA) (E := movie X) trace.curry trace_base

def cap : C(I × SigmaA.carrier,X.carrier) :=
  let f : C(SigmaA.carrier,C(I,X.carrier)) := topMap.f
  ⟨fun z => f z.2 z.1,by fun_prop⟩

theorem cap_wrap (s : I) (z : Circle) (a : Stage) :
    cap (s,wrap S1 (z,a)) = wrap Moore2 (disk (s,z),a) := by
  have E := (wrap_collapse S1).descendMap_apply (D := SigmaA) (E := movie X)
    trace.curry trace_base (z,a)
  exact congrArg (fun f : C(I,X.carrier) => f s) E

theorem cap_base (s : I) : cap (s,SigmaA.pt) = X.pt :=
  congrArg (fun f : C(I,X.carrier) => f s) topMap.base

theorem cap_zero (x : SigmaA.carrier) : cap (0,x) = inclusion.f (F.val x) := by
  obtain ⟨⟨z,a⟩,rfl⟩ := (wrap_collapse S1).onto x
  rw [cap_wrap,disk_zero,F_wrap,inc_wrap]

theorem cap_one (x : SigmaA.carrier) : cap (1,x) = X.pt := by
  obtain ⟨⟨z,a⟩,rfl⟩ := (wrap_collapse S1).onto x
  rw [cap_wrap,disk_one,wrap_base]
  rfl

theorem cover (x : X.carrier) :
    (∃ z, x = inclusion.f z) ∨ ∃ s z, x = cap (s,z) := by
  obtain ⟨⟨y,a⟩,rfl⟩ := (wrap_collapse Moore2).onto x
  refine Quot.inductionOn y ?_
  rintro (z|⟨s,z⟩)
  · exact .inl ⟨wrap S1 (z,a),(inc_wrap _ _).symm⟩
  · exact .inr ⟨s,wrap S1 (z,a),(cap_wrap _ _ _).symm⟩

end Barratt.Fold

end

/-! To give a pointed map on X, it suffices to give its values on two
copies of the suspended bottom, joined according to F. We first lift
through the Moore relation, then through the smash and suspensions. -/
noncomputable section
namespace Barratt.Fold

open scoped unitInterval
attribute [local instance] V_t2 V_compact X_t2 X_compact HP2_compact HP2_t2
  circle_compact circle_t2 Moore2_compact Moore2_t2

structure ConeData (T : Based) where
  low : C(SigmaA.carrier,T.carrier)
  high : C(I × SigmaA.carrier,T.carrier)
  base : low SigmaA.pt = T.pt
  side (s : I) : high (s,SigmaA.pt) = T.pt
  floor (x : SigmaA.carrier) : high (0,x) = low (F.val x)
  tip (x : SigmaA.carrier) : high (1,x) = T.pt

namespace ConeData
variable {T : Based} (d : ConeData T)

def prep : C(Moore2.carrier,C(Stage,T.carrier)) := by
  let f : C(Circle × Stage,T.carrier) := d.low.comp (wrap S1)
  let g : C((I × Circle) × Stage,T.carrier) :=
    ⟨fun z => d.high (z.1.1,wrap S1 (z.1.2,z.2)),by fun_prop⟩
  refine ⟨Quot.lift (Sum.elim f.curry g.curry) ?_,
    continuous_quot_lift _ (f.curry.continuous.sumElim g.curry.continuous)⟩
  intro x y he
  apply ContinuousMap.ext
  intro a
  cases he with
  | attach z =>
    change d.high (0,wrap S1 (z,a)) = d.low (wrap S1 (z^4,a))
    rw [d.floor,F_wrap]
  | tip z =>
    change d.high (1,wrap S1 (z,a)) = d.low (wrap S1 (S1.pt,a))
    rw [d.tip,wrap_base]
    exact d.base.symm
  | base s =>
    change d.high (s,wrap S1 (S1.pt,a)) = d.low (wrap S1 (S1.pt,a))
    rw [wrap_base]
    exact (d.side s).trans d.base.symm

theorem prep_base (z : Moore2.carrier × Stage) (h : wrap Moore2 z = X.pt) :
    d.prep.uncurry z = T.pt := by
  rcases z with ⟨y,a⟩
  rcases (wrap_zero _ _ _).mp h with rfl|e
  · change d.low (wrap S1 (S1.pt,a)) = T.pt
    rw [wrap_base]
    exact d.base
  refine Quot.inductionOn y ?_
  rintro (z|⟨s,z⟩)
  · change d.low (wrap S1 (z,a)) = T.pt
    rw [wrap_ext _ _ _ e]
    exact d.base
  · change d.high (s,wrap S1 (z,a)) = T.pt
    rw [wrap_ext _ _ _ e]
    exact d.side s

def realise : X.Map T :=
  (wrap_collapse Moore2).descendMap (D := X) (E := T) d.prep.uncurry d.prep_base

theorem at_wrap (y : Moore2.carrier) (a : Stage) :
    d.realise.f (wrap Moore2 (y,a)) = d.prep y a :=
  (wrap_collapse Moore2).descendMap_apply (D := X) (E := T) _ _ _

theorem at_inc (x : SigmaA.carrier) :
    d.realise.f (inclusion.f x) = d.low x := by
  obtain ⟨⟨z,a⟩,rfl⟩ := (wrap_collapse S1).onto x
  rw [inc_wrap,d.at_wrap]
  rfl

theorem at_cap (s : I) (x : SigmaA.carrier) :
    d.realise.f (cap (s,x)) = d.high (s,x) := by
  obtain ⟨⟨z,a⟩,rfl⟩ := (wrap_collapse S1).onto x
  rw [cap_wrap,d.at_wrap]
  rfl

end ConeData

end Barratt.Fold

end

/-! Parameterised maps of the reduced cone. -/
noncomputable section
namespace Barratt.Fold

open scoped unitInterval
attribute [local instance] V_t2 V_compact X_t2 X_compact

structure Sweep where
  low : C(I × SigmaA.carrier,X.carrier)
  high : C((I × SigmaA.carrier) × I,X.carrier)
  base (t : I) : low (t,SigmaA.pt) = X.pt
  side (t s : I) : high ((t,SigmaA.pt),s) = X.pt
  floor (t : I) (x : SigmaA.carrier) : high ((t,x),0) = low (t,F.val x)
  tip (t : I) (x : SigmaA.carrier) : high ((t,x),1) = X.pt

namespace Sweep
variable (d : Sweep)

def data : ConeData (movie X) where
  low := (show C(SigmaA.carrier × I,X.carrier) from
    ⟨fun z => d.low (z.2,z.1),by fun_prop⟩).curry
  high := (show C((I × SigmaA.carrier) × I,X.carrier) from
    ⟨fun z => d.high ((z.2,z.1.2),z.1.1),by fun_prop⟩).curry
  base := ContinuousMap.ext d.base
  side s := ContinuousMap.ext fun t => d.side t s
  floor x := ContinuousMap.ext fun t => d.floor t x
  tip x := ContinuousMap.ext fun t => d.tip t x

def run : C(I,End X) :=
  let f : C(X.carrier,C(I,X.carrier)) := d.data.realise.f
  let g : C(I × X.carrier,X.carrier) := ⟨fun z => f z.2 z.1,by fun_prop⟩
  ⟨fun t => ⟨g.curry t,congrArg (fun u : C(I,X.carrier) => u t) d.data.realise.base⟩,
    g.curry.continuous.subtype_mk _⟩

theorem on_low (t : I) (x : SigmaA.carrier) :
    (d.run t).val (inclusion.f x) = d.low (t,x) :=
  congrArg (fun u : C(I,X.carrier) => u t) (d.data.at_inc x)

theorem on_high (t s : I) (x : SigmaA.carrier) :
    (d.run t).val (cap (s,x)) = d.high ((t,x),s) :=
  congrArg (fun u : C(I,X.carrier) => u t) (d.data.at_cap s x)

theorem eq (t : I) (f : End X)
    (lo : ∀ x, d.low (t,x) = f.val (inclusion.f x))
    (hi : ∀ s x, d.high ((t,x),s) = f.val (cap (s,x))) : d.run t = f := by
  apply hom_ext
  intro z
  rcases cover z with ⟨x,rfl⟩|⟨s,x,rfl⟩
  · exact (d.on_low t x).trans (lo x)
  · exact (d.on_high t s x).trans (hi s x)

theorem joins : Joined (d.run 0) (d.run 1) := ⟨⟨d.run,rfl,rfl⟩⟩

end Sweep

theorem by_cover {f g : End X}
    (lo : ∀ x, f.val (inclusion.f x) = g.val (inclusion.f x))
    (hi : ∀ s x, f.val (cap (s,x)) = g.val (cap (s,x))) : f = g := by
  apply hom_ext
  intro z
  rcases cover z with ⟨x,rfl⟩|⟨s,x,rfl⟩
  · exact lo x
  · exact hi s x

end Barratt.Fold

end
