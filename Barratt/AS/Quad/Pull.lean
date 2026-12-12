import Barratt.AS.Grid.Basic

/-! The contracting operation on quadrilinear expressions
commutes with every change of vertices. -/
noncomputable section
namespace Barratt.AS.Quad
variable {X Y : Type} {f : X → Y}

def Compatible (f : X → Y) (F : Quad X) (G : Quad Y) :=
  ∀ a b c e, pull f (G a b c e) = F (pull f a) (pull f b) (pull f c) (pull f e)

variable {F F' : Quad X} {G G' : Quad Y}
theorem Compatible.zero (f : X → Y) : Compatible f 0 0 := fun _ _ _ _ => rfl
theorem Compatible.add (h : Compatible f F G) (g : Compatible f F' G') :
    Compatible f (F+F') (G+G') := by
  intro a b c e; simp only [Pi.add_apply,pull_add,h a b c e,g a b c e]

theorem Compatible.diff (h : Compatible f F G) : Compatible f (Quad.diff F) (Quad.diff G) := by
  intro a b c e; rw [Quad.diff,Quad.diff,← d_pull,h]

theorem Compatible.R (h : Compatible f F G) : Compatible f (Quad.R F) (Quad.R G) :=
  h.add (fun a b c e => h c e a b)
theorem Compatible.C (h : Compatible f F G) : Compatible f (Quad.C F) (Quad.C G) :=
  h.add (fun a b c e => h b a e c)
theorem Compatible.diag (h : Compatible f F G) : Compatible f (Quad.diag F) (Quad.diag G) :=
  fun a b c e => h a c b e

theorem pull_k (f : X → Y) (x : X) (u : Co Y F₂) :
    pull f (Bin.K (f x) u) = Bin.K x (pull f u) := by
  funext l; cases l <;> rfl
theorem pull_p (f : X → Y) (x : X) (u : Co Y F₂) :
    pull f (Bin.P (f x) u) = Bin.P x (pull f u) := by
  funext l; rcases l with _|⟨_,_|⟨_,_⟩⟩ <;> rfl

theorem Compatible.step (h : Compatible f F G) : Compatible f (Quad.step F) (Quad.step G) := by
  intro a b c e
  funext l
  rcases l with _|⟨x,l⟩
  · rfl
  · have g (i j k t : Co Y F₂) : G i j k t ((x::l).map f) =
        F (pull f i) (pull f j) (pull f k) (pull f t) (x::l) := congrFun (h i j k t) _
    simp only [List.map_cons] at g
    simp only [pull_apply,List.map_cons,Quad.step,g,pull_k,pull_p]

theorem Compatible.stage (h : Compatible f F G) (n : ℕ) :
    Compatible f (Quad.stage F n) (Quad.stage G n) := by
  induction n with
  | zero => exact Compatible.zero _
  | succ n ih => exact (h.add ih.diff).step

theorem Compatible.fill (h : Compatible f F G) : Compatible f (Quad.fill F) (Quad.fill G) := by
  intro a b c e
  funext l
  rw [pull_apply,Quad.fill,List.length_map,Quad.fill]
  exact congrFun (h.stage l.length a b c e) l

theorem Compatible.correct {A : Grid X} {B : Grid Y} (h : ∀ i j, Compatible f (A i j) (B i j))
    (i j : ℕ) : Compatible f (Quad.correct A i j) (Quad.correct B i j) := by
  rw [correct_eq,correct_eq]
  unfold bd solution
  apply (h _ _).add
  apply Compatible.add
  · split
    · exact Compatible.zero _
    · exact (Compatible.correct h (i-1) j).fill.R
  · split
    · exact Compatible.zero _
    · exact (Compatible.correct h i (j-1)).fill.C
termination_by i+j

end Barratt.AS.Quad
