import Barratt.Cohen.Detection

/-! Arrange all subsequences of length three in lexicographic
order. Concatenation is performed before taking homotopy classes. -/
noncomputable section
namespace Barratt.Cohen

namespace Shuffle
open Height Reduced
variable {A : Based} {N : Type*} [Monoid N]
local notation "V" => A.carrier

def one (g : V → N) (l : List V) := (l.map g).prod
def two (g : V → V → N) : List V → N
  | [] => 1
  | b::l => one (g b) l * two g l
def three (g : V → V → V → N) : List V → N
  | [] => 1
  | b::l => two (g b) l * three g l

def cross (g : V → V → V → V → N) (x y : List V) := one (fun a => three (g a) y) x

theorem one_pt (g : V → N) (h : ∀ a, g a = 1) (l : List V) : one g l = 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => change g a * one g l = 1;rw [h,ih,mul_one]

theorem two_pt (g : V → V → N) (h : ∀ a b, g a b = 1) (l : List V) : two g l = 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [two,one_pt _ (h a),one_mul,ih]

theorem three_pt (g : V → V → V → N) (h : ∀ a b d, g a b d = 1) (l : List V) :
    three g l = 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [three,two_pt _ (h a),one_mul,ih]

theorem red_one (g : V → N) (h : g A.pt = 1) (l : List V) : one g (red A l) = one g l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have e (x : V) (w : List V) : one g (x :: w) = g x * one g w := rfl
    by_cases q : b = A.pt
    · subst b; rw [red_pt,ih,e,h,one_mul]
    rw [red_cons q,e,ih,e]

theorem red_two (g : V → V → N) (h : ∀ a b, a = A.pt ∨ b = A.pt → g a b = 1)
    (l : List V) : two g (red A l) = two g l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases q : b = A.pt
    · subst b; rw [red_pt,ih,two,one_pt _ (fun x => h _ x (.inl rfl)),one_mul]
    rw [red_cons q,two,ih,red_one _ (h _ _ (.inr rfl)),two]

theorem red_three (g : V → V → V → N) (h : ∀ a b c, a = A.pt ∨ b = A.pt ∨ c = A.pt →
    g a b c = 1) (l : List V) : three g (red A l) = three g l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases q : b = A.pt
    · subst b; rw [red_pt,ih,three,two_pt _ (fun x y => h _ x y (.inl rfl)),one_mul]
    rw [red_cons q,three,ih,red_two _ (fun x y e => h _ x y (.inr e)),three]

theorem red_cross (g : V → V → V → V → N)
    (h : ∀ a b c d, a = A.pt ∨ b = A.pt ∨ c = A.pt ∨ d = A.pt → g a b c d = 1)
    (x y : List V) : cross g (red A x) (red A y) = cross g x y := by
  have E (a : V) : three (g a) (red A y) = three (g a) y :=
    red_three _ (fun _ _ _ e => h _ _ _ _ (.inr e)) _
  simp only [cross,E]
  exact red_one _ (three_pt _ (fun _ _ _ => h _ _ _ _ (.inl rfl)) _) _

theorem one_four (g : V → N) (x : Tups A 4) :
    one g (List.ofFn x) = g (x 0) * (g (x 1) * (g (x 2) * g (x 3))) := by
  simp [one,List.ofFn_succ]

theorem three_four (g : V → V → V → N) (x : Tups A 4) :
    three g (List.ofFn x) = g (x 0) (x 1) (x 2) * (g (x 0) (x 1) (x 3) *
      (g (x 0) (x 2) (x 3) * g (x 1) (x 2) (x 3))) := by
  simp [three,two,one,List.ofFn_succ,mul_assoc]

end Shuffle

end Barratt.Cohen

end

/-! A pairing on two fourth stages. Read one letter from the first
word and an increasing triple from the second. The order of the
sixteen resulting Moore loops is compatible with every deletion. -/
noncomputable section
namespace Barratt.Cohen

namespace Shuffle
open Height LoopFam Reduced
open scoped unitInterval commutatorElement
attribute [local instance] Y_compact Y_t2 X_t2

open Topology
abbrev J := St Y 4
abbrev Ix := Fin 4

def quad (a b c d : Y.carrier) : Run X := run ![a,b,c,d]

theorem quad_pt (a b c d : Y.carrier) (h : a = Y.pt ∨ b = Y.pt ∨ c = Y.pt ∨ d = Y.pt) :
    quad a b c d = 1 := by
  apply run_zero
  rcases h with h | h | h | h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩

def take4 (a b c d : Ix) : C(T × T,T) :=
  ⟨fun z => ![z.1 a,z.2 b,z.2 c,z.2 d], by
    apply continuous_pi
    intro i
    fin_cases i
    · exact (continuous_apply a).comp continuous_fst
    · exact (continuous_apply b).comp continuous_snd
    · exact (continuous_apply c).comp continuous_snd
    · exact (continuous_apply d).comp continuous_snd⟩

def cell (a b c d : Ix) (z : T × T) := run (take4 a b c d z)

def row (a : Ix) (z : T × T) := cell a 0 1 2 z *
  (cell a 0 1 3 z * (cell a 0 2 3 z * cell a 1 2 3 z))

def grid (z : T × T) := row 0 z * (row 1 z * (row 2 z * row 3 z))

theorem cell_var (a b c d : Ix) : Run.Varies (cell a b c d) :=
  varies.comp (take4 a b c d).continuous

theorem row_var (a : Ix) : Run.Varies (row a) :=
  (cell_var a 0 1 2).mul ((cell_var a 0 1 3).mul ((cell_var a 0 2 3).mul (cell_var a 1 2 3)))

theorem grid_var : Run.Varies grid :=
  (row_var 0).mul ((row_var 1).mul ((row_var 2).mul (row_var 3)))

def matrix (z : J × J) := cross quad (normal Y z.1.val) (normal Y z.2.val)

def π : C(T × T,J × J) := ⟨Prod.map (proj Y 4) (proj Y 4),by fun_prop⟩

theorem grid_matrix (z : T × T) : matrix (π z) = grid z := by
  change cross quad (red Y (List.ofFn z.1)) (red Y (List.ofFn z.2)) = _
  rw [red_cross quad quad_pt,cross,one_four]
  simp only [three_four]
  rfl

theorem π_quot : IsQuotientMap π := by
  have e : Function.Surjective π :=
    (proj_surj Y 4).prodMap (proj_surj Y 4)
  exact π.continuous.isClosedMap.isQuotientMap π.continuous e

theorem grid_fac : Function.FactorsThrough (Run.loops grid_var) π := by
  intro u v h
  have e : grid u = grid v := by rw [← grid_matrix,← grid_matrix,h]
  apply Path.ext
  funext t
  rw [Run.loops_eval,Run.loops_eval,e]

def pair : LoopFam (J × J) X := π_quot.lift (Run.loops grid_var) grid_fac

theorem pair_π : pair.comp π = Run.loops grid_var := π_quot.lift_comp _ _

theorem pair_eval (z : J × J) (t : I) :
    pair z t = (matrix z).atTime (t.val*(matrix z).len) := by
  obtain ⟨x,rfl⟩ := π_quot.surjective z
  change pair.comp π x t = _
  rw [pair_π,Run.loops_eval,grid_matrix]

theorem pair_zero (z : J × J) (h : z.1 = (stage Y 4).pt ∨ z.2 = (stage Y 4).pt) :
    pair z = Path.refl X.pt := by
  have e : matrix z = 1 := by
    rcases h with h|h
    · unfold matrix;rw [h];rfl
    · unfold matrix;rw [h]
      exact one_pt _ (fun _ => rfl) _
  apply Path.ext
  funext t
  rw [pair_eval,e]
  rfl

end Shuffle

end Barratt.Cohen

end

/-! On the diagonal twelve of the sixteen commutators have
repeated inputs. The first two of the remaining four cancel. -/
noncomputable section
namespace Barratt.Cohen

namespace Shuffle
open Height LoopFam Reduced
open scoped unitInterval commutatorElement
attribute [local instance] Y_compact Y_t2 X_t2

abbrev m (a b c d : Ix) := M (F.letter a) (F.letter b) (F.letter c) (F.letter d)

theorem repeat_m (a b c d : Ix) (h : a = b ∨ a = c ∨ a = d) : m a b c d = 1 := by
  rcases h with rfl|rfl|rfl
  · simp [m,M]
  · apply commutatorElement_eq_one_iff_commute.mpr
    apply F.comm a <;> simp [F.zero]
  · apply commutatorElement_eq_one_iff_commute.mpr
    apply F.comm a <;> simp [F.zero]

theorem invert_m (a b c d : Ix) : m b a c d = (m a b c d)⁻¹ := by
  have P : Commute ⁅F.letter a,F.letter b⁆ (m a b c d) := by
    apply F.comm a <;> simp [m,M,F.zero]
  unfold m M
  rw [← commutatorElement_inv (F.letter a) (F.letter b),
    commutatorElement_inv_left,← commutatorElement_inv
      ⁅F.letter a,F.letter b⁆ ⁅F.letter c,F.letter d⁆]
  exact P.inv_right.inv_mul_cancel

theorem commute_m (a b c d u v z : Ix) : Commute (m a b c d) (m a u v z) := by
  apply F.comm a <;> simp [m,M,F.zero]

def diag (U : Type) [TopologicalSpace U] : C(U,U × U) := ⟨fun x => (x,x),by fun_prop⟩

theorem diag_cell (a b c d : Ix) :
    cls (Run.loops ((cell_var a b c d).comp (diag T).continuous)) = m a b c d :=
  run_cls a b c d

theorem four_loops {D : Based} {U : Type} [TopologicalSpace U] {w x y z : U → Run D}
    (a : Run.Varies w) (b : Run.Varies x) (c : Run.Varies y) (d : Run.Varies z) :
    cls (Run.loops (a.mul (b.mul (c.mul d)))) =
      cls (Run.loops a) * (cls (Run.loops b) * (cls (Run.loops c) * cls (Run.loops d))) := by
  rw [Run.mul_cls a (b.mul (c.mul d)),Run.mul_cls b (c.mul d),Run.mul_cls c d]

theorem diag_row (a : Ix) : cls (Run.loops ((row_var a).comp (diag T).continuous)) =
    m a 0 1 2 * (m a 0 1 3 * (m a 0 2 3 * m a 1 2 3)) := by
  let L (b c d : Ix) := (cell_var a b c d).comp (diag T).continuous
  exact (four_loops (L 0 1 2) (L 0 1 3) (L 0 2 3) (L 1 2 3)).trans
    (congrArg₂ (· * ·) (diag_cell _ _ _ _) (congrArg₂ (· * ·) (diag_cell _ _ _ _)
      (congrArg₂ (· * ·) (diag_cell _ _ _ _) (diag_cell _ _ _ _))))

theorem diag_grid : cls (Run.loops (grid_var.comp (diag T).continuous)) =
    m 0 1 2 3 * (m 1 0 2 3 * (m 2 0 1 3 * m 3 0 1 2)) := by
  let R (a : Ix) := (row_var a).comp (diag T).continuous
  refine (four_loops (R 0) (R 1) (R 2) (R 3)).trans ?_
  unfold R
  rw [diag_row,diag_row,diag_row,diag_row]
  simp only [repeat_m _ _ _ _ (.inl rfl),repeat_m _ _ _ _ (.inr (.inl rfl)),
    repeat_m _ _ _ _ (.inr (.inr rfl)),mul_one,one_mul]

def diagonal := pair.comp (diag J)

set_option maxHeartbeats 1300000 in
theorem diag_pull :
    pre (proj Y 4) X (cls diagonal) = (m 0 2 1 3 * m 0 3 1 2)⁻¹ := by
  have h : diagonal.comp (proj Y 4) = (Run.loops grid_var).comp (diag T) :=
    congrArg (fun f : LoopFam (T × T) X => f.comp (diag T)) pair_π
  rw [pre_cls,h]
  refine diag_grid.trans ?_
  rw [invert_m 0 1,invert_m 0 2,invert_m 0 3,mul_inv_cancel_left,mul_inv_rev,
    (commute_m 0 2 1 3 3 1 2).inv_left.inv_right.eq]

end Shuffle

end Barratt.Cohen

end

/-! A shuffle relation on the fourth stage. The difference between
the three pairings and the first one factors, up to pointed homotopy,
through the reduced diagonal. -/
noncomputable section
namespace Barratt.Cohen

namespace Shuffle
open Height LoopFam Reduced
open scoped unitInterval commutatorElement
attribute [local instance] Y_compact Y_t2 X_t2

def firstPair : LoopFam W.carrier X := MY.f

theorem firstPair_base : firstPair W.pt = Path.refl X.pt := MY.base

theorem firstPair_pull : pre (q Y 4) X (cls firstPair) = m 0 1 2 3 := by
  rw [pre_cls]
  exact (clean_cls Collar.mixed rawM rawM_zero).trans rawM_cls

theorem MY_four : cls firstPair ^ 4 = 1 := by
  let g := mul firstPair firstPair
  let f := mul g g
  have E : cls f = cls firstPair ^ 4 := by
    change cls (mul (mul firstPair firstPair) (mul firstPair firstPair)) = _
    rw [cls_mul,cls_mul,← sq,← sq,← pow_mul]
  have eg : g W.pt = Path.refl X.pt := mul_base firstPair_base firstPair_base
  rw [← E]
  apply cls_of_homotopic (g := unit _ X)
  apply ContinuousMap.HomotopicRel.homotopic (S := {W.pt})
  apply smash_rel Collar.mixed f (unit _ X) (mul_base eg eg) rfl
  rw [← pre_cls,E,map_pow,firstPair_pull]
  let i : F.K 0 →* G T X := (F.face 0).ker.subtype
  rw [m,← val_pairing]
  change i (pairing F 0 1 2 3) ^ 4 = 1
  rw [← map_pow,pairing_four F 0 1 2 3 (letter_four _),map_one]

def allQ := threePairs.comp Q4
def oneQ := firstPair.comp Q4

theorem all_base : allQ J4.pt = Path.refl X.pt :=
  (congrArg threePairs Q4_pt).trans threePairs_base

theorem one_base : oneQ J4.pt = Path.refl X.pt :=
  (congrArg firstPair Q4_pt).trans firstPair_base

theorem diag_base : diagonal J4.pt = Path.refl X.pt := pair_zero _ (.inl rfl)

theorem shuffle : cls allQ * cls diagonal = cls oneQ := by
  apply pull_injective Collar.mixed 4 X
  rw [map_mul,diag_pull,allQ,oneQ,pre_cls,pre_cls,ContinuousMap.comp_assoc,
    ContinuousMap.comp_assoc,Q4,Q_proj,← pre_cls,← pre_cls,pull_three,firstPair_pull]
  change m 0 1 2 3 * m 0 2 1 3 * m 0 3 1 2 * (m 0 2 1 3 * m 0 3 1 2)⁻¹ = _
  rw [mul_assoc (m 0 1 2 3),mul_inv_cancel_right]

theorem shuffle_rel : (mul allQ diagonal).HomotopicRel oneQ {J4.pt} :=
  (point_iff (stageCollar Collar.mixed 4) _ _ (mul_base all_base diag_base) one_base).mpr
    ((cls_mul _ _).trans shuffle)

end Shuffle

end Barratt.Cohen

end

/-! The eighth power on the looped fourth stage reduces to twice
one pairing. This holds for every parameter space. -/
noncomputable section
namespace Barratt.Cohen

namespace Shuffle
open Height LoopFam Reduced
open scoped unitInterval commutatorElement
attribute [local instance] Y_compact Y_t2 X_t2

open Second Cellular
variable {U : Type} [TopologicalSpace U] (u : LoopFam U J4)

def secondStage := spin u (stageEval 4) (stage_base 4)
def simple := spin u oneQ one_base
def residual := spin u (theta4.comp Q4) ((congrArg theta4 Q4_pt).trans theta4_base)

theorem after_diagonal : cls (spin u diagonal diag_base) = 1 :=
  diagonal_zero (E := loops X) u pair (fun _ => pair_zero _ (.inr rfl))
    (fun _ => pair_zero _ (.inl rfl))

theorem cancel : cls (spin u allQ all_base) = cls (simple u) := by
  let c := stageCollar Collar.mixed 4
  have E := spin_eq u c (mul_base all_base diag_base) one_base
    ((cls_mul _ _).trans shuffle)
  rw [spin_mul u c all_base diag_base,after_diagonal,mul_one] at E
  exact E

theorem single : cls (residual u) = cls (simple u) ^ 2 := by
  change cls (spin u (mul allQ allQ) (mul_base all_base all_base)) = _
  rw [spin_mul u (stageCollar Collar.mixed 4) all_base all_base,cancel,sq]

theorem eighth : cls (secondStage u) ^ 8 = cls (residual u) := by
  rw [secondStage,← spin_pow u (stageCollar Collar.mixed 4)]
  exact spin_eq u (stageCollar Collar.mixed 4) _ _ ((Double.power_family _ _).trans fourth)

theorem surviving : cls (secondStage u) ^ 8 = cls (simple u) ^ 2 :=
  (eighth u).trans (single u)

theorem second_sixteen : cls (secondStage u) ^ 16 = 1 :=
  spin_power u (stageCollar Collar.mixed 4) (stage_base _) (stage_upper Fold.four 4 (by decide))

theorem simple_four : cls (simple u) ^ 4 = 1 := by
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,← surviving,← pow_mul]
  exact second_sixteen u

theorem residual_two : cls (residual u) ^ 2 = 1 := by
  rw [← eighth,← pow_mul]
  exact second_sixteen u

theorem orders (h : cls (secondStage u) ^ 8 ≠ 1) :
    orderOf (cls (secondStage u)) = 16 ∧ orderOf (cls (residual u)) = 2 ∧
    orderOf (cls (simple u)) = 4 := by
  have n : cls (residual u) ≠ 1 := (eighth u) ▸ h
  exact ⟨orderOf_eq_prime_pow (p := 2) (n := 3) h (second_sixteen u),
    orderOf_eq_prime_pow (p := 2) (n := 0) (by simpa using n) (residual_two u),
    orderOf_eq_prime_pow (p := 2) (n := 1) (by rw [pow_one,← single];exact n) (simple_four u)⟩

end Shuffle

end Barratt.Cohen

end

/-! A single pairing detects the sphere, before and after the
second adjunction. -/
noncomputable section
namespace Barratt.Cohen

namespace Shuffle
open Height LoopFam Reduced
open scoped unitInterval commutatorElement
attribute [local instance] Y_compact Y_t2 X_t2

open Second Cellular
attribute [local instance] AS.sphere_compact AS.cube_t2

theorem spin_comp {A B D : Based} {U : Type} [TopologicalSpace U] (u : LoopFam U B)
    (k : B.Map A) (v : LoopFam A.carrier D) (p : v A.pt = Path.refl D.pt) :
    spin u (v.comp k.f) ((congrArg v k.base).trans p) = spin (push k u) v p := by
  apply ContinuousMap.ext
  intro x
  apply Path.ext
  rfl

theorem pull_via (v : LoopFam J4.carrier X) (p : v J4.pt = Path.refl X.pt)
    (h : ∀ u : LoopFam Double.S100.carrier J4, cls (spin u v p) = 1)
    (f : S.Map J4) : cls (v.comp f.f) = 1 := by
  apply roll (v.comp f.f) ((congrArg v f.base).trans p)
  rw [spin_comp]
  exact h _

theorem pulled_diagonal (f : S.Map J4) : cls (diagonal.comp f.f) = 1 :=
  pull_via diagonal diag_base after_diagonal f

theorem pulled_cancel (f : S.Map J4) :
    cls (threePairs.comp (Q4.comp f.f)) = cls (firstPair.comp (Q4.comp f.f)) := by
  have P := congrArg (pre f.f X) shuffle
  rw [map_mul,pre_cls,pre_cls,pre_cls,pulled_diagonal,mul_one] at P
  exact P

theorem first_square (f : S.Map J4) :
    cls (theta4.comp (Q4.comp f.f)) = cls (firstPair.comp (Q4.comp f.f)) ^ 2 := by
  rw [← pulled_cancel,← pre_cls,theta4_cls,map_pow,pre_cls]

theorem same_sphere : ∃ f : S.Map J4,
    original.HomotopicRel ((stageEval 4).comp f.f) {S.pt} ∧
    cls (firstPair.comp (Q4.comp f.f)) ^ 2 = cls original ^ 8 ∧
    orderOf (cls (firstPair.comp (Q4.comp f.f))) = 4 := by
  obtain ⟨f,h⟩ := pointed_through
  have e := (first_square f).symm.trans ((value f.f).symm.trans
    (congrArg (fun z => z ^ 8) (cls_of_homotopic h.homotopic).symm))
  refine ⟨f,h,e,orderOf_eq_prime_pow (p := 2) (n := 1) ?_ (pre_power _ _ MY_four)⟩
  rw [pow_one,e];exact nonzero

theorem MY_order : orderOf (cls firstPair) = 4 := by
  obtain ⟨f,_,e,_⟩ := same_sphere
  refine orderOf_eq_prime_pow (p := 2) (n := 1) ?_ MY_four
  rw [pow_one]
  intro h
  exact nonzero (e.symm.trans (pre_power _ _ h))

theorem twice_lift : ∃ f : S.Map J4, (secondStage (tilted f)).Homotopic Double.a := by
  obtain ⟨f,h⟩ := pointed_through
  refine ⟨f,?_⟩
  rw [← original_slice]
  exact (along_rel (E := loops X) slice original_pt
    ((congrArg (stageEval 4) f.base).trans (stage_base 4)) h).symm

theorem double_detected : ∃ u : LoopFam Double.S100.carrier J4,
    u Double.S100.pt = Path.refl J4.pt ∧
    (secondStage u).Homotopic Double.a ∧
    cls (residual u) = cls Double.a ^ 8 ∧
    cls (simple u) ^ 2 = cls Double.a ^ 8 ∧
    orderOf (cls (secondStage u)) = 16 ∧ orderOf (cls (residual u)) = 2 ∧
    orderOf (cls (simple u)) = 4 := by
  obtain ⟨f,h⟩ := twice_lift
  have e := congrArg (fun z => z ^ 8) (cls_of_homotopic h)
  exact ⟨tilted f,tilted_base f,h,(eighth _).symm.trans e,(surviving _).symm.trans e,
    orders _ (fun n => Double.eight_nonzero (e.symm.trans n))⟩

end Shuffle

end Barratt.Cohen

end
