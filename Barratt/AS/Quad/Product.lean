import Barratt.AS.Grid.Basic

section

/-! Linearity on the four inputs and on finite sums of operations. -/
namespace Barratt.AS.Quad
variable {X ι : Type} {F G : Quad X}

theorem bit (x : F₂) : x = 0 ∨ x = 1 := (by decide : ∀ y : F₂, y = 0 ∨ y = 1) x

theorem Good.smul (h : Good F) (x : F₂) : Good (x • F) := by
  rcases bit x with rfl|rfl
  · rw [zero_smul]; exact Good.zero
  · rw [one_smul]; exact h

theorem Same.smul (h : Same F G) (x : F₂) : Same (x • F) (x • G) := by
  rcases bit x with rfl|rfl
  · rw [zero_smul,zero_smul]; exact Same.refl _
  · rw [one_smul,one_smul]; exact h

theorem delta_smul (F : Quad X) (x : F₂) : delta (x • F) = x • delta F := by
  rcases bit x with rfl|rfl <;> simp [delta_zero]

theorem Same.sum (s : Finset ι) (f g : ι → Quad X) (h : ∀ i, Same (f i) (g i)) :
    Same (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro a b c e ha hb hc he
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => h i _ _ _ _ ha hb hc he

theorem delta_sum (s : Finset ι) (f : ι → Quad X) :
    delta (∑ i ∈ s, f i) = ∑ i ∈ s, delta (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,delta_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha,delta_add,ih]

theorem row_add (F G : Quad X) : row (F+G) = row F + row G := rfl
theorem col_add (F G : Quad X) : col (F+G) = col F + col G := rfl

theorem row_sum (s : Finset ι) (f : ι → Quad X) :
    row (∑ i ∈ s, f i) = ∑ i ∈ s, row (f i) := by
  funext a b c e; simp only [row,Finset.sum_apply]

theorem col_sum (s : Finset ι) (f : ι → Quad X) :
    col (∑ i ∈ s, f i) = ∑ i ∈ s, col (f i) := by
  funext a b c e; simp only [col,Finset.sum_apply]

theorem C_sum (s : Finset ι) (f : ι → Quad X) :
    C (∑ i ∈ s, f i) = ∑ i ∈ s, C (f i) := by
  simp only [C,Finset.sum_add_distrib,col_sum]

theorem R_sum (s : Finset ι) (f : ι → Quad X) :
    R (∑ i ∈ s, f i) = ∑ i ∈ s, R (f i) := by
  simp only [R,Finset.sum_add_distrib,row_sum]

theorem C_row (F : Quad X) : C (row F) = row (C F) := rfl

def flip₁ (F : Quad X) : Quad X := fun a b c e => F b a c e
def flip₂ (F : Quad X) : Quad X := fun a b c e => F a b e c

theorem Good.flip₂ (h : Good F) : Good (Quad.flip₂ F) :=
  ⟨fun _ _ _ _ _ => h.a₁ _ _ _ _ _,fun _ _ _ _ _ => h.a₂ _ _ _ _ _,
   fun _ _ _ _ _ => h.a₄ _ _ _ _ _,fun _ _ _ _ _ => h.a₃ _ _ _ _ _,
   fun _ _ _ _ => h.nil _ _ _ _,fun e => h.loc (by tauto)⟩

theorem Same.flip₂ (h : Same F G) : Same (Quad.flip₂ F) (Quad.flip₂ G) :=
  fun _ _ _ _ a b c e => h _ _ _ _ a b e c

theorem delta_flip₂ (F : Quad X) : delta (flip₂ F) = flip₂ (delta F) := by
  funext a b c e; simp only [flip₂,delta]; abel

theorem flip₂_add (F G : Quad X) : flip₂ (F+G) = flip₂ F + flip₂ G := rfl
theorem flip₂_twice (F : Quad X) : flip₂ (flip₂ F) = F := rfl
theorem flip₂_flip₁ (F : Quad X) : flip₂ (flip₁ F) = col F := rfl

end Barratt.AS.Quad

end

section

/-! Composition of a bilinear operation with higher products
on the two rows. -/
namespace Barratt.AS.Quad
variable {X : Type} {H : Bin X}

def block (H : Bin X) (i k : ℕ) : Quad X :=
  fun a b c e => H (higher i a b) (higher k c e)

theorem block_good (h : Bin.Good H) (g : Bin.Local H) (i k : ℕ) : Good (block H i k) := by
  constructor
  · intros; simp only [block,higher_add,h.left]
  · intros; simp only [block,higher_right_add,h.left]
  · intros; simp only [block,higher_add,h.right]
  · intros; simp only [block,higher_right_add,h.right]
  · intros; exact h.nil _ _
  · intro S a b c e he
    rcases he with ha|hb|hc|he
    · exact g (.inl (Van.higher_both (.inl ha) _))
    · exact g (.inl (Van.higher_both (.inr hb) _))
    · exact g (.inr (Van.higher_both (.inl hc) _))
    · exact g (.inr (Van.higher_both (.inr he) _))

def firstFace (H : Bin X) (i k : ℕ) : Quad X :=
  if i = 0 then 0 else block H (i-1) k + flip₁ (block H (i-1) k)

def lastFace (H : Bin X) (i k : ℕ) : Quad X :=
  if k = 0 then 0 else block H i (k-1) + flip₂ (block H i (k-1))

theorem face₁ (h : Bin.Good H) (i k : ℕ) (a b c e : Co X F₂)
    (ha : a [] = 0) (hb : b [] = 0) :
    H (d (higher i a b)) (higher k c e) = firstFace H i k a b c e +
      block H i k (d a) b c e + block H i k a (d b) c e := by
  cases i with
  | zero => rw [d_low _ _ ha hb,h.left,firstFace,if_pos rfl]; simp [block]
  | succ i =>
    simp only [d_higher,h.left,firstFace,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,
      Pi.add_apply,block,flip₁]

theorem face₂ (h : Bin.Good H) (i k : ℕ) (a b c e : Co X F₂)
    (hc : c [] = 0) (he : e [] = 0) :
    H (higher i a b) (d (higher k c e)) = lastFace H i k a b c e +
      block H i k a b (d c) e + block H i k a b c (d e) := by
  cases k with
  | zero => rw [d_low _ _ hc he,h.right,lastFace,if_pos rfl]; simp [block]
  | succ k =>
    simp only [d_higher,h.right,lastFace,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,
      Pi.add_apply,block,flip₂]

theorem block_delta (h : Bin.Good H) (i k : ℕ) :
    Same (delta (block H i k))
      (block (Bin.delta H) i k + firstFace H i k + lastFace H i k) := by
  intro a b c e ha hb hc he
  simp only [delta,Pi.add_apply,block,Bin.delta,face₁ h _ _ _ _ _ _ ha hb,
    face₂ h _ _ _ _ _ _ hc he]
  funext l; simp only [Pi.add_apply]; grind

end Barratt.AS.Quad

end
