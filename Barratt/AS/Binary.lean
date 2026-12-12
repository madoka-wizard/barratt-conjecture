import Barratt.AS.HigherProps

/-! Bilinear operations on cochains. The differential uses addition
throughout, since the ground field has characteristic two. -/
namespace Barratt.AS

abbrev Bin (X : Type) := Co X F₂ → Co X F₂ → Co X F₂

namespace Bin
variable {X : Type} {S : Set X} {F G : Bin X}

def delta (F : Bin X) : Bin X :=
  fun u v => d (F u v) + F (d u) v + F u (d v)

def swap (F : Bin X) : Bin X := fun u v => F v u
def sym (F : Bin X) : Bin X := F + swap F

structure Good (F : Bin X) : Prop where
  left : ∀ a b c, F (a+b) c = F a c + F b c
  right : ∀ a b c, F a (b+c) = F a b + F a c
  nil : ∀ a b, F a b [] = 0

def VanOp (S : Set X) (F : Bin X) :=
  ∀ a b, a [] = 0 → b [] = 0 → Van S (F a b)

def Local (F : Bin X) :=
  ∀ {S : Set X} {a b : Co X F₂}, Van S a ∨ Van S b → Van S (F a b)

def Silent (S : Set X) (F : Bin X) := ∀ a b, Van S (F a b)

theorem Good.zero : Good (0 : Bin X) := by
  constructor
  · intro a b c; exact (zero_add _).symm
  · intro a b c; exact (zero_add _).symm
  · intros; rfl

theorem Good.left_zero (h : Good F) (v) : F 0 v = 0 := by
  have e := h.left 0 0 v
  rwa [zero_add,twice_zero] at e

theorem Good.right_zero (h : Good F) (u) : F u 0 = 0 := by
  have e := h.right u 0 0
  rwa [zero_add,twice_zero] at e

theorem Good.add (h : Good F) (k : Good G) : Good (F+G) := by
  constructor
  · intro a b c; simp only [Pi.add_apply,h.left,k.left]; abel
  · intro a b c; simp only [Pi.add_apply,h.right,k.right]; abel
  · intro a b; simp only [Pi.add_apply,h.nil,k.nil,add_zero]

theorem Good.swap (h : Good F) : Good (Bin.swap F) :=
  ⟨fun a b c => h.right c a b,fun a b c => h.left b c a,fun _ _ => h.nil _ _⟩

theorem Good.sym (h : Good F) : Good (Bin.sym F) := h.add h.swap

theorem Good.delta (h : Good F) : Good (Bin.delta F) := by
  constructor
  · intro a b c; simp only [Bin.delta,h.left,d_add]; abel
  · intro a b c; simp only [Bin.delta,h.right,d_add]; abel
  · intro a b; simp only [Bin.delta,Pi.add_apply,d_nil,h.nil,add_zero]

theorem delta_add (F G : Bin X) : delta (F+G) = delta F + delta G := by
  funext u v; simp only [delta,Pi.add_apply,d_add]; abel

theorem delta_sym (F : Bin X) : delta (sym F) = sym (delta F) := by
  rw [sym,delta_add]
  funext u v; simp only [Pi.add_apply,swap,sym,delta]; abel

theorem delta_delta (h : Good F) : delta (delta F) = 0 := by
  funext u v
  simp only [delta,d_add,d_d,h.left_zero,h.right_zero,zero_add,add_zero]
  funext l; simp only [Pi.add_apply,Pi.zero_apply]; grind

theorem sym_sym (F : Bin X) : sym (sym F) = 0 := by
  funext u v
  change F u v + F v u + (F v u + F u v) = 0
  rw [add_comm (F v u),twice_zero]

theorem Local.add (h : Local F) (k : Local G) : Local (F+G) :=
  fun e => (h e).add (k e)

theorem Local.sym (h : Local F) : Local (Bin.sym F) := fun e => (h e).add (h e.symm)

theorem Silent.add (h : Silent S F) (k : Silent S G) : Silent S (F+G) :=
  fun a b => (h a b).add (k a b)
theorem Silent.sym (h : Silent S F) : Silent S (Bin.sym F) :=
  fun a b => (h a b).add (h b a)

theorem VanOp.add (h : VanOp S F) (k : VanOp S G) : VanOp S (F+G) :=
  fun a b ha hb => (h a b ha hb).add (k a b ha hb)

theorem VanOp.sym (h : VanOp S F) : VanOp S (Bin.sym F) :=
  fun a b ha hb => (h a b ha hb).add (h b a hb ha)

theorem VanOp.zero (S : Set X) : VanOp S (0 : Bin X) := fun _ _ _ _ => Van.zero _

theorem good_higher (i : ℕ) : Good (higher (X := X) i) :=
  ⟨fun _ _ _ => higher_add _ _ _ _,fun _ _ _ => higher_right_add _ _ _ _,
    fun _ _ => higher_nil _ _ _⟩

theorem local_higher (i : ℕ) : Local (higher (X := X) i) :=
  fun h => Van.higher_both h i

end Bin
end Barratt.AS
