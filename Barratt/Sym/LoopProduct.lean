import Barratt.Sym.Q.Arithmetic

/-! Products of iterated pointed loop objects. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

def both : (S T : Obj) → (k : ℕ) → Map (prod (loops S k) (loops T k)) (loops (prod S T) k)
  | _,_,0 => ident _
  | S,T,k+1 => (both (L S) (L T) k).then (within (loopsPair S T) k)

def together (S T : Obj) (k : ℕ) : Map (loops (prod S T) k) (prod (loops S k) (loops T k)) :=
  (within (left S T) k).pair (within (right S T) k)

theorem both_left (S T : Obj) (k : ℕ) :
    (both S T k).then (within (left S T) k) = left _ _ := by
  induction k generalizing S T with
  | zero => rfl
  | succ k ih =>
    change (both (L S) (L T) k).then
      ((within (loopsPair S T) k).then (within (loopOver (left S T)) k)) = _
    rw [← within_comp]
    exact ih _ _

theorem both_right (S T : Obj) (k : ℕ) :
    (both S T k).then (within (right S T) k) = right _ _ := by
  induction k generalizing S T with
  | zero => rfl
  | succ k ih =>
    change (both (L S) (L T) k).then
      ((within (loopsPair S T) k).then (within (loopOver (right S T)) k)) = _
    rw [← within_comp]
    exact ih _ _

theorem both_plus (a : Stages S k d) :
    (both S S k).then (within a.law.plus k) = a.bottom.law.plus := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    change (both (L S) (L S) k).then
      ((within (loopsPair S S) k).then (within (loopOver a.law.plus) k)) = _
    rw [← within_comp]
    exact ih a.after

theorem within_id (S : Obj) (k : ℕ) : within (ident S) k = ident _ := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih => exact ih (L S)

theorem within_zero (S T : Obj) (k : ℕ) : within (Map.zero S T) k = Map.zero _ _ := by
  induction k generalizing S T with
  | zero => rfl
  | succ k ih => exact ih (L S) (L T)

theorem within_pair (f : Map U S) (g : Map U T) (k : ℕ) :
    ((within f k).pair (within g k)).then (both S T k) = within (f.pair g) k := by
  induction k generalizing U S T with
  | zero => rfl
  | succ k ih =>
    change (((within (loopOver f) k).pair (within (loopOver g) k)).then
      (both (L S) (L T) k)).then (within (loopsPair S T) k) = _
    rw [ih,← within_comp]; rfl

theorem together_both (S T : Obj) (k : ℕ) : (together S T k).then (both S T k) = ident _ := by
  rw [together,within_pair]; exact within_id _ _

theorem both_together (S T : Obj) (k : ℕ) : (both S T k).then (together S T k) = ident _ :=
  Map.ext (fun x => Prod.ext (congrArg (fun z => z.app x) (both_left S T k))
    (congrArg (fun z => z.app x) (both_right S T k)))

theorem both_axis (S T : Obj) (k : ℕ) :
    (axis _ _).then (both S T k) = within (axis S T) k := by
  have h := within_pair (ident S) (Map.zero S T) k
  rw [within_id,within_zero] at h; exact h

theorem both_other (S T : Obj) (k : ℕ) :
    (other _ _).then (both S T k) = within (other S T) k := by
  have h := within_pair (Map.zero T S) (ident T) k
  rw [within_id,within_zero] at h; exact h

theorem both_swap (S T : Obj) (k : ℕ) :
    (swap _ _).then (both S T k) = (both T S k).then (within (swap T S) k) := by
  unfold swap; rw [← within_pair]
  change ((right _ _).pair (left _ _)).then (both S T k) =
    (((both T S k).then (within (right T S) k)).pair
      ((both T S k).then (within (left T S) k))).then (both S T k)
  rw [both_left,both_right]

end Barratt.Sym
