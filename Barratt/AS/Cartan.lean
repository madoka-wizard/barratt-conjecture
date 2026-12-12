import Barratt.AS.Iterate
import Barratt.AS.Sq.Susp

section

/-! The two sides of the product formula, viewed as bilinear operations
in the first class while the second cocycle is fixed. -/
namespace Barratt.AS.Bin

variable {X : Type} {S : Set X} {y z : Co X F₂} {F : Bin X}

def outside (y : Co X F₂) (i : ℕ) : Bin X :=
  fun a b => higher i (cup a y) (cup b y)

def after (z : Co X F₂) (F : Bin X) : Bin X :=
  fun a b => cup (F a b) z

def inside (y : Co X F₂) (i : ℕ) : Bin X :=
  ∑ j ∈ Finset.range (i+1), after (higher (i-j) y y) (higher j)

def comparison (y : Co X F₂) (i : ℕ) := outside y i + inside y i

theorem outside_good (y : Co X F₂) (i : ℕ) : Good (outside y i) := by
  constructor
  · intro a b c; simp only [outside,cup_add,higher_add]
  · intro a b c; simp only [outside,cup_add,higher_right_add]
  · intros; exact higher_nil _ _ _

theorem outside_local (y : Co X F₂) (i : ℕ) : Local (outside y i) := fun h =>
  Van.higher_both (h.imp (fun e => e.cup_left _) (fun e => e.cup_left _)) _

theorem outside_silent (hy : Van S y) (i : ℕ) : Silent S (outside y i) :=
  fun _ _ => Van.higher_both (.inl (hy.cup_right _)) _

theorem Good.after (h : Good F) (z : Co X F₂) : Good (Bin.after z F) := by
  constructor
  · intro a b c; simp only [Bin.after,h.left,cup_add]
  · intro a b c; simp only [Bin.after,h.right,cup_add]
  · intros; rfl

theorem Local.after (h : Local F) (z : Co X F₂) : Local (Bin.after z F) :=
  fun e => (h e).cup_left _

theorem after_silent (hz : Van S z) (F : Bin X) : Silent S (after z F) :=
  fun _ _ => hz.cup_right _

theorem Good.sum {ι : Type} (s : Finset ι) (f : ι → Bin X) (h : ∀ i, Good (f i)) :
    Good (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Good.zero
  | @insert a s ha ih => rw [Finset.sum_insert ha]; exact (h a).add ih

theorem Local.sum {ι : Type} (s : Finset ι) (f : ι → Bin X) (h : ∀ i, Local (f i)) :
    Local (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact fun _ => Van.zero _
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact Local.add (F := f a) (G := ∑ i ∈ s, f i) (h a) ih

theorem Silent.sum {ι : Type} (s : Finset ι) (f : ι → Bin X) (h : ∀ i, Silent S (f i)) :
    Silent S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact fun _ _ => Van.zero _
  | @insert a s ha ih => rw [Finset.sum_insert ha]; exact (h a).add ih

theorem comparison_system (y : Co X F₂) : System (comparison y) := by
  constructor
  · intro i
    exact (outside_good _ _).add (Good.sum _ _ fun j => (good_higher j).after _)
  · intro i
    apply Local.add (F := outside y i) (G := inside y i) (outside_local _ _)
    exact Local.sum _ _ fun j => Local.after (F := higher j) (local_higher _) _

theorem comparison_silent (hy : Van S y) (i : ℕ) : Silent S (comparison y i) :=
  (outside_silent hy i).add (Silent.sum _ _ fun _ =>
    after_silent (Van.higher_both (.inl hy) _) _)

theorem low_cup {a b : Co X F₂} (ha : a [] = 0) (hb : b [] = 0) :
    d (cup a b) = cup (d a) b + cup a (d b) := by
  simpa only [higher_zero] using d_low a b ha hb

theorem outside_delta (hy : y [] = 0) (hc : Van S (d y)) (i : ℕ)
    (a b : Co X F₂) (ha : a [] = 0) (hb : b [] = 0)
    (l : List X) (hl : ∀ x ∈ l, x ∈ S) :
    delta (outside y i) a b l = deltaCup i (cup a y) (cup b y) l := by
  have e := Van.higher_both (v := cup b y) (.inl (hc.cup_right a)) i l hl
  have f := Van.higher_both (u := cup a y) (.inr (hc.cup_right b)) i l hl
  simp only [delta,deltaCup,outside,low_cup ha hy,low_cup hb hy,higher_add,higher_right_add,
    Pi.add_apply,e,f,add_zero]

theorem outside_low (hy : y [] = 0) (hc : Van S (d y)) : VanOp S (delta (outside y 0)) := by
  intro a b ha hb l hl
  rw [outside_delta hy hc _ _ _ ha hb l hl,deltaCup_zero,cup_nil,cup_nil,scale_zero,
    scale_zero,zero_add]; rfl

theorem outside_next (hy : y [] = 0) (hc : Van S (d y)) (i : ℕ) :
    VanOp S (delta (outside y (i+1)) + sym (outside y i)) := by
  intro a b ha hb l hl
  change delta (outside y (i+1)) a b l + sym (outside y i) a b l = 0
  rw [outside_delta hy hc _ _ _ ha hb l hl,deltaCup_succ]
  exact congrFun (twice_zero (sym (outside y i) a b)) l

end Barratt.AS.Bin

end

section

/-! The differential of the sum of products is computed separately
at the zero face and at every positive index. -/
namespace Barratt.AS.Bin

variable {X : Type} {S : Set X} {y z : Co X F₂}

theorem after_delta (hz : z [] = 0) (hc : Van S (d z)) (i : ℕ)
    (a b : Co X F₂) (l : List X) (hl : ∀ x ∈ l, x ∈ S) :
    delta (after z (higher i)) a b l = cup (deltaCup i a b) z l := by
  simp only [delta,after,deltaCup,low_cup (higher_nil _ _ _) hz,cup_add,Pi.add_apply,
    hc.cup_right _ l hl,add_zero]

theorem after_low (hz : z [] = 0) (hc : Van S (d z)) :
    VanOp S (delta (after z (higher 0))) := by
  intro a b ha hb l hl
  rw [after_delta hz hc _ _ _ l hl,deltaCup_zero,ha,hb,scale_zero,scale_zero,zero_add,zero_cup]
  rfl

theorem after_next (hz : z [] = 0) (hc : Van S (d z)) (j : ℕ) :
    VanOp S (delta (after z (higher (j+1))) + sym (after z (higher j))) := by
  intro a b _ _ l hl
  change delta (after z (higher (j+1))) a b l + sym (after z (higher j)) a b l = 0
  rw [after_delta hz hc _ _ _ l hl,deltaCup_succ,cup_add]
  exact congrFun (twice_zero (sym (after z (higher j)) a b)) l

theorem square_van (hy : y [] = 0) (hc : Van S (d y)) (i : ℕ) :
    Van S (d (higher i y y)) := by
  rw [d_square _ _ hy]
  exact (Van.higher_both (.inl hc) _).add (Van.higher_both (.inr hc) _)

theorem inside_low (hy : y [] = 0) (hc : Van S (d y)) :
    VanOp S (delta (inside y 0)) := by
  rw [inside,Finset.sum_range_one]
  exact after_low (higher_nil _ _ _) (square_van hy hc _)

theorem combine {A B C D : Bin X} (h : VanOp S (A+B)) (k : VanOp S (C+D)) :
    VanOp S (A+C+(B+D)) := by
  rw [add_add_add_comm]; exact h.add k

theorem distribute {ι : Type} (s : Finset ι) (f g : ι → Bin X)
    (h : ∀ i, VanOp S (delta (f i) + sym (g i))) :
    VanOp S (delta (∑ i ∈ s, f i) + sym (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    intro a b _ _ l _
    simp [delta,sym,swap]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha,delta_add,sym_add]
    exact combine (h a) ih

theorem inside_next (hy : y [] = 0) (hc : Van S (d y)) (i : ℕ) :
    VanOp S (delta (inside y (i+1)) + sym (inside y i)) := by
  rw [inside,inside,Finset.sum_range_succ',delta_add,add_right_comm]
  apply VanOp.add
  · apply distribute
    intro j
    rw [Nat.add_sub_add_right]
    exact after_next (higher_nil _ _ _) (square_van hy hc _) _
  · exact after_low (higher_nil _ _ _) (square_van hy hc _)

theorem cup_unit (hy : y [] = 0) : cup (unit X) y = y := by
  funext l
  cases l with
  | nil => exact hy.symm
  | cons x l => rw [unit,vertex_cup,one_mul]

theorem inside_unit (y : Co X F₂) (i : ℕ) :
    inside y i (unit X) (unit X) = higher i y y := by
  have h : Len (0+1) (unit X) := vertex_len _
  rw [inside,Finset.sum_apply,Finset.sum_apply,Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.mpr (Nat.succ_pos i))]
  · rw [after,higher_top h,cup_unit (higher_nil _ _ _),Nat.sub_zero]
  · intro j _ hj
    rw [after,higher_too_far h h (.inl (Nat.pos_of_ne_zero hj)),zero_cup]

theorem comparison_valid (hy : y [] = 0) (hc : Van S (d y)) : Valid S (comparison y) := by
  constructor
  · intro i
    rw [comparison,Pi.add_apply,Pi.add_apply,outside,cup_unit hy,inside_unit,twice_zero]
    exact Van.zero _
  · rw [comparison,delta_add]; exact (outside_low hy hc).add (inside_low hy hc)
  · intro i
    rw [comparison,comparison,delta_add,sym_add]
    exact combine (outside_next hy hc _) (inside_next hy hc _)

end Barratt.AS.Bin

end

section

/-! Reindex the diagonal higher products by the increases in degree.
Terms outside the admissible range vanish before passing to cohomology. -/
namespace Barratt.AS

variable {X : Type} {u v : Co X F₂} {n m : ℕ}

def productSum (n m i : ℕ) (u v : Co X F₂) :=
  ∑ j ∈ Finset.range (i+1), cup (sq n j u) (sq m (i-j) v)

theorem productSum_large (u v : Co X F₂) (i : ℕ) (hi : n+m < i) :
    productSum n m i u v = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : n < j
  · rw [sq_unstable h,zero_cup]
  · rw [sq_unstable (show m < i-j by omega),cup_zero]

theorem inside_product (hu : Len (n+1) u) (hv : Len (m+1) v) (i : ℕ) (hi : i ≤ n+m) :
    Bin.inside v (n+m-i) u u = productSum n m i u v := by
  rw [Bin.inside,Finset.sum_apply,Finset.sum_apply,productSum]
  rw [← Finset.sum_filter_of_ne (p := fun j => j ≤ n ∧ n+m-i-j ≤ m) (by
    intro j _ hj
    by_contra! h
    apply hj
    rw [Bin.after]
    by_cases h' : n < j
    · rw [higher_too_far hu hu (.inl h'),zero_cup]
    · rw [higher_too_far hv hv (.inl (h (by omega))),cup_zero])]
  symm
  rw [← Finset.sum_filter_of_ne (p := fun j => j ≤ n ∧ i-j ≤ m) (by
    intro j _ hj
    by_contra! h
    apply hj
    by_cases h' : n < j
    · rw [sq_unstable h',zero_cup]
    · rw [sq_unstable (h (by omega)),cup_zero])]
  apply Finset.sum_nbij' (fun j => n-j) (fun j => n-j)
  · simp only [Finset.mem_filter,Finset.mem_range]; intros; omega
  · simp only [Finset.mem_filter,Finset.mem_range]; intros; omega
  · simp only [Finset.mem_filter,Finset.mem_range]; intros; omega
  · simp only [Finset.mem_filter,Finset.mem_range]; intros; omega
  · intro j hj
    simp only [Finset.mem_filter,Finset.mem_range] at hj
    rw [Bin.after,sq,sq,if_pos hj.2.1,if_pos hj.2.2,
      show n+m-i-(n-j) = m-(i-j) by omega]

theorem comparison_product (hu : Len (n+1) u) (hv : Len (m+1) v) (i : ℕ) (hi : i ≤ n+m) :
    Bin.comparison v (n+m-i) u u = sq (n+m) i (cup u v) - productSum n m i u v := by
  rw [Bin.comparison,Pi.add_apply,Pi.add_apply,Bin.outside,inside_product hu hv i hi,
    sq,if_pos hi,sub_two]

end Barratt.AS

end

section

/-! The Cartan formula with a primitive supported off both relative
subspaces. This form is used to pass from products to smash products. -/
namespace Barratt.AS
open Filter Set Topology

variable {X : Type} [TopologicalSpace X] {u v : Co X F₂} {n m : ℕ}

theorem comparison_away [Nonempty X] (hu : Closed u) (hv : Closed v) (i : ℕ) :
    Away (fun x => Germ x u ∨ Germ x v) (Bin.comparison v i u u) := by
  let F := Bin.correct (Bin.comparison v) i
  have g : Bin.Good F := (Bin.comparison_system v).correct_good _
  refine ⟨Bin.fill F u u,?_,g.fill.nil _ _,?_⟩
  · intro x
    obtain ⟨S,hS,hs⟩ := hu x
    obtain ⟨T,hT,ht⟩ := hv x
    exact ⟨S ∩ T,inter_mem hS hT,(Bin.comparison_valid hv.nil (ht.mono inter_subset_right)).diagonal
      (Bin.comparison_system _) i u hu.nil (hs.mono inter_subset_left)⟩
  · rintro x (⟨S,hS,hs⟩|⟨S,hS,hs⟩)
    · have h : Bin.Local F := (Bin.comparison_system v).correct_local _
      exact ⟨S,hS,Bin.Local.fill (F := F) h (.inl hs)⟩
    · have h : Bin.Silent S F := Bin.correct_silent (Bin.comparison_silent hs) _
      exact ⟨S,hS,h.fill _ _⟩

theorem cartan [Nonempty X] (hu : Len (n+1) u) (hv : Len (m+1) v)
    (h : Closed u) (k : Closed v) (i : ℕ) :
    Away (fun x => Germ x u ∨ Germ x v) (sq (n+m) i (cup u v) - productSum n m i u v) := by
  by_cases e : i ≤ n+m
  · rw [← comparison_product hu hv i e]; exact comparison_away h k _
  · rw [sq_unstable (not_le.mp e),productSum_large _ _ _ (not_le.mp e),sub_zero]
    exact ⟨0,by rw [d_zero,sub_zero]; exact Null.zero,rfl,fun _ _ => Germ.zero⟩

theorem cartan_value [Nonempty X] (hu : Len (n+1) u) (hv : Len (m+1) v)
    (h : Closed u) (k : Closed v) (i : ℕ) :
    value (sq (n+m) i (cup u v)) =
      ∑ j ∈ Finset.range (i+1), value (cup (sq n j u) (sq m (i-j) v)) := by
  rw [← map_sum]
  obtain ⟨w,hw,_⟩ := cartan hu hv h k i
  exact eq_value.mpr ⟨w,hw⟩

end Barratt.AS

end

/-! Cartan's formula on smash products. -/
noncomputable section
namespace Barratt.AS

section sums
variable {X Y ι R : Type} [Ring R] [TopologicalSpace X] {x : X}

theorem Germ.sum (s : Finset ι) (f : ι → Co X R) (h : ∀ i, Germ x (f i)) :
    Germ x (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Germ.zero
  | @insert a s ha ih => rw [Finset.sum_insert ha]; exact (h a).add ih

theorem Null.sum_congr (s : Finset ι) (f g : ι → Co X R) (h : ∀ i, Null (f i - g i)) :
    Null ((∑ i ∈ s, f i) - ∑ i ∈ s, g i) := by
  rw [← Finset.sum_sub_distrib]
  exact fun x => Germ.sum _ _ fun i => h i x

omit [TopologicalSpace X] in
theorem pull_sum (q : X → Y) (s : Finset ι) (f : ι → Co Y R) :
    pull q (∑ i ∈ s, f i) = ∑ i ∈ s, pull q (f i) := by
  funext l; rw [pull_apply,Finset.sum_apply,Finset.sum_apply]; rfl

end sums

attribute [local instance] based_nonempty Based.smash_compact Based.smash_t2

variable {D E : Based} [CompactSpace D.carrier] [T2Space D.carrier]
  [CompactSpace E.carrier] [T2Space E.carrier] {n m : ℕ}

theorem Red.cartan (u : Red D F₂ n) (v : Red E F₂ m) (i : ℕ) :
    value ((u.smash v).square i).co =
      ∑ j ∈ Finset.range (i+1), value ((u.square j).smash (v.square (i-j))).co := by
  rw [← map_sum,eq_value]
  obtain ⟨w,hw,_,hg⟩ := AS.cartan (u.dim.pull (@Prod.fst _ E.carrier))
    (v.dim.pull (@Prod.snd D.carrier _)) (u.closed.pull continuous_fst)
      (v.closed.pull continuous_snd) i
  apply (smash_collapse D E).exact_of_pull
    (((u.smash v).square i).base.sub (Germ.sum _ _ fun j =>
      ((u.square j).smash (v.square (i-j))).base)) (w := w)
  · rw [pull_sub,pull_sum]
    apply Null.chain _ hw
    apply Null.minus
    · rw [show ((u.smash v).square i).co = sq (n+m) i (u.smash v).co from rfl,sq_pull]
      exact (u.smash_pull v).sq_congr _ _
    · apply Null.sum_congr
      intro j
      have e := (u.square j).smash_pull (v.square (i-j))
      unfold cross at e
      simp only [square,sq_pull] at e
      exact e
  · rintro ⟨x,y⟩ h
    apply hg
    rcases (D.smash_eq_base_iff E x y).mp h with rfl | rfl
    · exact .inl (u.base.pull (f := Prod.fst) (x := (D.pt,y)) continuous_fst.continuousAt)
    · exact .inr (v.base.pull (f := Prod.snd) (x := (x,E.pt)) continuous_snd.continuousAt)

end Barratt.AS

end
