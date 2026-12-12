import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Group

/-! Collection in an abelian normal subgroup. Only five terms
can remain in the word lengths considered here. -/
noncomputable section
namespace Barratt.Height

variable {G N : Type*} [Group G] [CommGroup N] {n r : ℕ}

def delta (a : N →* N) : N →* N where
  toFun x := a x * x⁻¹
  map_one' := by simp
  map_mul' x y := by rw [map_mul,mul_inv_rev]; ac_rfl

theorem shift (a : N →* N) (x : N) : a x = x * delta a x := by
  change _ = x * (a x * x⁻¹)
  rw [mul_left_comm,mul_inv_cancel,mul_one]

def layer (x y z v w : N) (m : ℕ) :=
  x ^ m * y ^ m.choose 2 * z ^ m.choose 3 * v ^ m.choose 4 * w ^ m.choose 5

theorem layer_step (a : N →* N) {x y z v w : N}
    (b : delta a x = y) (c : delta a y = z) (d : delta a z = v)
    (e : delta a v = w) (f : delta a w = 1) (m : ℕ) :
    x * a (layer x y z v w m) = layer x y z v w (m+1) := by
  simp only [layer,map_mul,map_pow]
  rw [shift a x,shift a y,shift a z,shift a v,shift a w,b,c,d,e,f,mul_one,
    Nat.choose_succ_succ m 1,Nat.choose_succ_succ m 2,Nat.choose_succ_succ m 3,
    Nat.choose_succ_succ m 4,Nat.choose_one_right,pow_succ]
  simp only [pow_add,mul_pow,show Nat.succ 1 = 2 from rfl,show Nat.succ 2 = 3 from rfl,
    show Nat.succ 3 = 4 from rfl,show Nat.succ 4 = 5 from rfl]
  ac_rfl

theorem collect (a : N →* N) (p : N →* G) (g : G) (h : ∀ u, g * p u = p (a u) * g)
    (x : N) (f : (delta a)^[5] x = 1) (m : ℕ) :
    (p x * g)^m = p (layer x (delta a x) ((delta a)^[2] x)
      ((delta a)^[3] x) ((delta a)^[4] x) m) * g^m := by
  induction m with
  | zero => simp [layer]
  | succ m ih =>
    rw [pow_succ',ih,mul_assoc,← mul_assoc g,h,← mul_assoc,← mul_assoc (p x),← map_mul,
      layer_step (z := (delta a)^[2] x) (v := (delta a)^[3] x) (w := (delta a)^[4] x)
        a rfl rfl rfl rfl f,mul_assoc,← pow_succ']

def Bounds (r n : ℕ) :=
  r ∣ n ∧ r ∣ n.choose 2 ∧ r ∣ n.choose 3 ∧ r ∣ n.choose 4 ∧ r ∣ n.choose 5

theorem four : Bounds 4 16 := by unfold Bounds; decide
theorem two : Bounds 2 8 := by unfold Bounds; decide

theorem repeated {x : N} (h : x^r = 1) (p : r ∣ n) : x^n = 1 := by
  obtain ⟨m,rfl⟩ := p
  rw [pow_mul,h,one_pow]

theorem powers (H : Bounds r n) (a : N →* N) (p : N →* G)
    (g : G) (h : ∀ u, g * p u = p (a u) * g) (x : N)
    (f : (delta a)^[5] x = 1) (u : x^r = 1) (v : g^n = 1) : (p x * g)^n = 1 := by
  have P (k : ℕ) : ((delta a)^[k] x)^r = 1 := by
    induction k with
    | zero => exact u
    | succ k ih => rw [Function.iterate_succ_apply',← map_pow,ih,map_one]
  obtain ⟨t,t₂,t₃,t₄,t₅⟩ := H
  have h1 : (delta a x)^r = 1 := P 1
  rw [collect a p g h x f,layer,repeated u t,repeated h1 t₂,repeated (P 2) t₃,
    repeated (P 3) t₄,repeated (P 4) t₅,v]
  simp

end Barratt.Height
