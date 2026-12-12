import Barratt.AS.Quad.Pull
import Barratt.AS.Cartan

/-! Naturality of the bilinear filler in the proof of the Cartan formula. -/
noncomputable section
namespace Barratt.AS.Bin
variable {X Y : Type} {f : X → Y}
variable {F F' : Bin X} {G G' : Bin Y}

def Compatible (f : X → Y) (F : Bin X) (G : Bin Y) :=
  ∀ a b, pull f (G a b) = F (pull f a) (pull f b)

theorem Compatible.zero (f : X → Y) : Compatible f 0 0 := fun _ _ => rfl

theorem Compatible.add (h : Compatible f F G) (g : Compatible f F' G') :
    Compatible f (F+F') (G+G') := by
  intro a b; simp only [Pi.add_apply,pull_add,h a b,g a b]

theorem Compatible.diff (h : Compatible f F G) : Compatible f (Bin.diff F) (Bin.diff G) := by
  intro a b; rw [Bin.diff,Bin.diff,← d_pull,h]

theorem Compatible.sym (h : Compatible f F G) : Compatible f (Bin.sym F) (Bin.sym G) :=
  h.add (fun a b => h b a)

theorem Compatible.step (h : Compatible f F G) : Compatible f (Bin.step F) (Bin.step G) := by
  intro a b
  funext l
  rcases l with _|⟨x,l⟩
  · rfl
  · have g (i j : Co Y F₂) : G i j ((x::l).map f) =
        F (pull f i) (pull f j) (x::l) := congrFun (h i j) _
    simp only [List.map_cons] at g
    simp only [pull_apply,List.map_cons,Bin.step,g,Quad.pull_k,Quad.pull_p]

theorem Compatible.stage (h : Compatible f F G) (n : ℕ) :
    Compatible f (Bin.stage F n) (Bin.stage G n) := by
  induction n with
  | zero => exact Compatible.zero _
  | succ n ih => exact (h.add ih.diff).step

theorem Compatible.fill (h : Compatible f F G) : Compatible f (Bin.fill F) (Bin.fill G) := by
  intro a b
  funext l
  rw [pull_apply,Bin.fill,List.length_map,Bin.fill]
  exact congrFun (h.stage l.length a b) l

theorem Compatible.correct {A : ℕ → Bin X} {B : ℕ → Bin Y}
    (h : ∀ i, Compatible f (A i) (B i)) (i : ℕ) :
    Compatible f (Bin.correct A i) (Bin.correct B i) := by
  induction i with
  | zero => exact h _
  | succ i ih => exact (h _).add ih.fill.sym

theorem Compatible.sum {A : ℕ → Bin X} {B : ℕ → Bin Y}
    (h : ∀ i, Compatible f (A i) (B i)) (n : ℕ) :
    Compatible f (∑ i ∈ Finset.range n, A i) (∑ i ∈ Finset.range n, B i) := by
  induction n with
  | zero => simpa only [Finset.range_zero,Finset.sum_empty] using Compatible.zero f
  | succ n ih => rw [Finset.sum_range_succ,Finset.sum_range_succ]; exact ih.add (h _)

theorem natural_comparison (f : X → Y) (v : Co Y F₂) (i : ℕ) :
    Compatible f (comparison (pull f v) i) (comparison v i) := by
  apply Compatible.add
  · intro a b; simp only [outside,pull_higher,pull_cup]
  · unfold inside
    apply Compatible.sum
    intro j a b
    simp only [after,pull_cup,pull_higher]

end Barratt.AS.Bin
