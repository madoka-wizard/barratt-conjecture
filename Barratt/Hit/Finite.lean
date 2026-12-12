import Barratt.Hit.Schedule

/-! Subdivision of the evaluation cube in one axis at a time.
Every new face lands at the base point because it corresponds to
a junction of the word. -/
noncomputable section
namespace Barratt.Hit
open LoopFam CubeMap Actual Function
open scoped unitInterval

abbrev Grid := Ix → Epoch

def warp (ρ : Grid) : C(Times,Times) :=
  ⟨fun t i => (ρ i).time (t i),by fun_prop⟩

def small (ρ : Grid) : Box := by
  refine ⟨actualBox.val.comp (warp ρ),?_⟩
  rintro t ⟨i,h⟩
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  change read (rawMixed x) (warp ρ t) = Target.pt
  apply read_zero _ _ i
  have he : rawMixed x ((ρ i).time (t i)) = X.pt := by
    rcases h with h|h
    · rw [h]; exact (ρ i).start x
    · rw [h]; exact (ρ i).finish x
  exact (congrArg (Bands.view i).f he).trans (Bands.view i).base

theorem small_val (ρ : Grid) (t : Times) (x : Params) :
    val (small ρ) t x = read (rawMixed x) (warp ρ t) := rfl

theorem warp_sub (ρ : Grid) (i : Ix) (a b : Epoch) (t : Times) (s : I)
    (e : b.time s = a.time (t i)) :
    warp (update ρ i b) (update t i s) = warp (update ρ i a) t := by
  funext j
  change (update ρ i b j).time ((update t i s) j) = (update ρ i a j).time (t j)
  by_cases h : j = i
  · subst j; simpa using e
  · simp [h]

theorem split_zone (ρ : Grid) (i : Ix) {l r : Tree} {τ : C(I,I)}
    (h : Fits (.node l r) τ) :
    small (update ρ i h.epoch) =
      GenLoop.transAt i (small (update ρ i h.left.epoch)) (small (update ρ i h.right.epoch)) := by
  apply GenLoop.ext
  intro t
  change actualBox (warp (update ρ i h.epoch) t) =
    if (t i:ℝ) ≤ 1/2 then
      actualBox (warp (update ρ i h.left.epoch) (update t i (early (t i))))
    else actualBox (warp (update ρ i h.right.epoch) (update t i (late (t i))))
  split
  · rw [warp_sub ρ i h.epoch h.left.epoch t _ (congrArg τ (lo_early _ ‹_›))]
  · rw [warp_sub ρ i h.epoch h.right.epoch t _ (congrArg τ (hi_late _ (le_of_not_ge ‹_›)))]

theorem cl_trans (i : Ix) (g k : Box) : cl (GenLoop.transAt i g k) = cl g * cl k := by
  rw [mul_comm]
  exact (HomotopyGroup.mul_spec (i := i) (p := k) (q := g)).symm

theorem subdivide (ρ : Grid) (i : Ix) {w : Tree} {τ : C(I,I)} (h : Fits w τ) (n : ℕ) :
    cl (small (update ρ i h.epoch)) =
      ((schedule w τ h n).map (fun a => cl (small (update ρ i a.zone)))).prod := by
  induction w generalizing τ n with
  | leaf => simp [schedule]
  | node l r a b => rw [schedule,List.map_append,List.prod_append,split_zone ρ i h,cl_trans,
      a h.left n,b h.right (n+l.count)]

def full : Grid := fun _ => fits_all.epoch

theorem expand (ρ : Grid) (i : Ix) (he : ρ i = fits_all.epoch) :
    cl (small ρ) = (allOcc.map (fun a => cl (small (update ρ i a.zone)))).prod := by
  have h := subdivide ρ i fits_all 0
  rwa [show update ρ i fits_all.epoch = ρ by rw [← he,update_eq_self]] at h

def four (a b c d : Occ) : Grid :=
  update (update (update (update full 0 a.zone) 1 b.zone) 2 c.zone) 3 d.zone

def block (a b c d : Occ) := small (four a b c d)

theorem all_blocks :
    cl actualBox =
    (allOcc.map fun a => (allOcc.map fun b => (allOcc.map fun c =>
      (allOcc.map fun d => cl (block a b c d)).prod).prod).prod).prod := by
  change cl (small full) = _
  rw [expand full 0 rfl]
  refine congrArg List.prod (List.map_congr_left ?_)
  intro a _
  rw [expand (update full 0 a.zone) 1 (by simp [full])]
  refine congrArg List.prod (List.map_congr_left ?_)
  intro b _
  rw [expand (update (update full 0 a.zone) 1 b.zone) 2 (by simp [full])]
  refine congrArg List.prod (List.map_congr_left ?_)
  intro c _
  exact expand (update (update (update full 0 a.zone) 1 b.zone) 2 c.zone) 3 (by simp [full])

end Barratt.Hit

end

/-! The contribution of a single ordered rectangle is the external
smash of four specified meridians, with one sign per reversed arc. -/
noncomputable section
namespace Barratt.Hit
open CubeMap Bands
open scoped unitInterval

def vec {U : Type} (a b c d : U) : Ix → U
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

def point (r : Ix → Ix) (x : Params) (t : Times) (i : Ix) :=
  (view i).f (arc x (r i) (t i))

theorem point_cont (r : Ix → Ix) :
    Continuous (fun z : Times × Params => join (point r z.2 z.1)) := by
  apply join.continuous.comp
  apply continuous_pi
  intro i
  have hc : Continuous (fun x : Params => letter x (r i)) := by
    generalize r i = j
    fin_cases j <;> simp only [letter] <;> fun_prop
  exact (view i).f.continuous.comp
    (Y.meridian.continuous.comp ((continuous_apply i |>.comp continuous_fst).prodMk
      (hc.comp continuous_snd)))

theorem point_dead (r : Ix → Ix) (x : Params) (h : x ∈ dead) (t : Times) :
    join (point r x t) = Target.pt :=
  join_inside h (fun i => arc x (r i) (t i)) (fun _ => ⟨_,_,rfl⟩)

theorem point_end (r : Ix → Ix) (x : Params) (t : Times) (h : t ∈ Cube.boundary Ix) :
    join (point r x t) = Target.pt := by
  obtain ⟨i,hi⟩ := h
  apply join_zero _ i
  apply Eq.trans _ (view i).base
  exact congrArg (view i).f (Y.meridian_base _ _ (hi.imp_right Or.inl))

def plain (r : Ix → Ix) : Box := by
  let e : C(Times × Params,Target.carrier) := ⟨_,point_cont r⟩
  let k : C(Times,ZeroMaps) := ⟨fun t => ⟨e.curry t,fun x hx => point_dead r x hx t⟩,
    e.curry.continuous.subtype_mk _⟩
  exact ⟨k,fun t ht => Subtype.ext (ContinuousMap.ext fun x => point_end r x t ht)⟩

theorem plain_val (r : Ix → Ix) (x : Params) (t : Times) :
    val (plain r) t x = join (point r x t) := rfl

def invert (i : Ix) (b : Bool) (g : Box) : Box := if b then GenLoop.symmAt i g else g

def wt (b : Bool) : ℤ := if b then -1 else 1

theorem invert_cl (i : Ix) (b : Bool) (g : Box) : cl (invert i b g) = cl g ^ wt b := by
  cases b
  · simp [invert,wt]
  · simp only [invert,wt,if_true,zpow_neg,zpow_one]
    exact (HomotopyGroup.inv_spec (i := i) (p := g)).symm

def reverseAt (i : Ix) (b : Bool) (t : Times) : Times :=
  fun j => if j = i then direct b (t i) else t j

theorem invert_val (i : Ix) (b : Bool) (g : Box) (x : Params) (t : Times) :
    val (invert i b g) t x = val g (reverseAt i b t) x := by
  cases b
  · have h : reverseAt i false t = t := by
      funext j
      by_cases e : j = i <;> simp [reverseAt,e,direct]
    rw [h]; rfl
  · rfl

def oriented (r : Ix → Ix) (b : Ix → Bool) :=
  invert 3 (b 3) (invert 2 (b 2) (invert 1 (b 1) (invert 0 (b 0) (plain r))))

def weight (b : Ix → Bool) : ℤ := wt (b 0) * wt (b 1) * wt (b 2) * wt (b 3)

theorem oriented_cl (r : Ix → Ix) (b : Ix → Bool) : cl (oriented r b) = cl (plain r) ^ weight b := by
  simp only [oriented,invert_cl,← zpow_mul,weight]

theorem oriented_val (r : Ix → Ix) (b : Ix → Bool) (t : Times) (x : Params) :
    val (oriented r b) t x = join (point r x (fun i => direct (b i) (t i))) := by
  simp only [oriented,invert_val,plain_val]
  apply congrArg (fun u => join (point r x u))
  funext i
  fin_cases i <;> rfl

theorem point_conditions {r : Ix → Ix} {x : Params} {t : Times}
    (h : join (point r x t) ≠ Target.pt) : r 0 = 0 ∧ Function.Injective r := by
  have hn : pinch.f (point r x t 0) ≠ Q.pt := fun e => h (join_first _ e)
  exact ⟨last_letter (i := r 0) (t := t 0) (x := x) hn,
    distinct (x := x) (u := t) (fun i he => h (join_zero _ i he))⟩

end Barratt.Hit

end

section

/-! Signed enumeration of admissible choices of four intervals in the
literal nested commutator. Separate from the geometric subdivision. -/
namespace Barratt.Hit.FiniteWord
abbrev Entry := ℕ × Mark
abbrev Key := Ix × Ix × Ix × Ix
abbrev Term := Key × ℤ
abbrev Poly := List Term

def key (a b c d : Entry) : Key := (a.2.id,b.2.id,c.2.id,d.2.id)
def term (a b c d : Entry) : Term :=
  (key a b c d,wt a.2.rev * wt b.2.rev * wt c.2.rev * wt d.2.rev)

def ok₁ (a : Entry) : Prop := a.2.id = 0
def ok₂ (a b : Entry) : Prop := b.1 < a.1 ∧ a.2.id ≠ b.2.id
def ok₃ (a b c : Entry) : Prop := c.1 < b.1 ∧ a.2.id ≠ c.2.id ∧ b.2.id ≠ c.2.id
def ok₄ (a b c d : Entry) : Prop :=
  d.1 < c.1 ∧ a.2.id ≠ d.2.id ∧ b.2.id ≠ d.2.id ∧ c.2.id ≠ d.2.id

instance (a : Entry) : Decidable (ok₁ a) := by unfold ok₁; infer_instance
instance (a b : Entry) : Decidable (ok₂ a b) := by unfold ok₂; infer_instance
instance (a b c : Entry) : Decidable (ok₃ a b c) := by unfold ok₃; infer_instance
instance (a b c d : Entry) : Decidable (ok₄ a b c d) := by unfold ok₄; infer_instance

def valid (a b c d : Entry) : Prop := ok₁ a ∧ ok₂ a b ∧ ok₃ a b c ∧ ok₄ a b c d
instance (a b c d : Entry) : Decidable (valid a b c d) := by unfold valid; infer_instance

def terms (w : List Entry) : Poly :=
  w.flatMap fun a => if ok₁ a then
    w.flatMap fun b => if ok₂ a b then
      w.flatMap fun c => if ok₃ a b c then
        w.flatMap fun d => if ok₄ a b c d then [term a b c d] else []
      else []
    else []
  else []

def addTerm (x : Term) : Poly → Poly
  | [] => [x]
  | y :: ys =>
    if x.1 = y.1 then
      if x.2 + y.2 = 0 then ys else (x.1,x.2 + y.2) :: ys
    else y :: addTerm x ys

def collect : Poly → Poly
  | [] => []
  | x :: xs => addTerm x (collect xs)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem computation : collect (terms (Tree.word.enumerate 0)) = [((0,1,2,3),-1)] := by
  decide +kernel

variable {G : Type} [CommGroup G] (f : Key → G)

def eval (p : Poly) : G := (p.map fun x => f x.1 ^ x.2).prod

theorem eval_cons (x : Term) (xs : Poly) : eval f (x::xs) = f x.1 ^ x.2 * eval f xs := by
  simp [eval]

theorem eval_add (x : Term) (p : Poly) :
    eval f (addTerm x p) = f x.1 ^ x.2 * eval f p := by
  induction p with
  | nil => rw [addTerm,eval_cons]
  | cons y ys ih =>
    rw [addTerm,eval_cons]
    split
    · rename_i h
      rw [← h,← mul_assoc,← zpow_add]
      split
      · rw [‹x.2 + y.2 = 0›,zpow_zero,one_mul]
      · rw [eval_cons]
    · rw [eval_cons,ih,mul_left_comm]

theorem eval_collect (p : Poly) : eval f (collect p) = eval f p := by
  induction p with
  | nil => rfl
  | cons x xs ih => rw [collect,eval_add,ih,eval_cons]

theorem total : eval f (terms (Tree.word.enumerate 0)) = (f (0,1,2,3))⁻¹ := by
  rw [← eval_collect,computation,eval_cons]
  simp [eval]

end Barratt.Hit.FiniteWord

end
