import Barratt.Height.Support

/-! Eighth powers in a frame on at most four letters. The only possible
survivor is twice the third iterated difference. -/
noncomputable section
namespace Barratt.Cohen

open Height

variable {N G ι : Type*} [CommGroup N] [Group G]

theorem eighth (a : N →* N) (p : N →* G)
    (g : G) (h : ∀ u, g * p u = p (a u) * g) (x : N)
    (f : (delta a)^[4] x = 1) (u : x^4 = 1) :
    (p x * g)^8 = p (((delta a)^[3] x)^2) * g^8 := by
  have P (k : ℕ) : ((delta a)^[k] x)^4 = 1 := by
    induction k with
    | zero => exact u
    | succ k ih => rw [Function.iterate_succ_apply',← map_pow,ih,map_one]
  have e : (delta a)^[5] x = 1 := by
    rw [Function.iterate_succ_apply',f,map_one]
  have h₁ : (delta a x)^4 = 1 := P 1
  have h₃ : ((delta a)^[3] x) ^ (Nat.choose 8 4) = ((delta a)^[3] x)^2 := by
    rw [show Nat.choose 8 4 = 4*17+2 by decide,pow_add,pow_mul,P,one_pow,one_mul]
  rw [collect a p g h x e,layer,repeated u (by decide : 4 ∣ 8),
    repeated h₁ (by decide : 4 ∣ Nat.choose 8 2),
    repeated (P 2) (by decide : 4 ∣ Nat.choose 8 3),h₃,f]
  simp

variable (S : Frame ι G) (i : ι)

def first : S.K i := ⟨S.letter i,S.zero i⟩

theorem first_four (h : S.letter i ^ 4 = 1) : first S i ^ 4 = 1 := by
  apply Subtype.ext
  exact h

theorem stop [Fintype ι] (k : ℕ) (l : List ι) (h : Fintype.card ι ≤ k) :
    (S.dif i (S.word l))^[k] (first S i) = 1 := by
  classical
  have a : S.Ready i (Finset.univ.erase i) (first S i) := by
    intro t ht
    have e : t = i := by simpa using ht
    subst t;exact S.zero _
  have c := Finset.card_erase_add_one (Finset.mem_univ i)
  rw [Finset.card_univ] at c
  exact S.nil i l k _ _ a (by omega)

theorem collect8 [Fintype ι] (l : List ι) (h : Fintype.card ι ≤ 4) (p : S.letter i ^ 4 = 1) :
    S.word (i::l) ^ 8 = (((S.dif i (S.word l))^[3] (first S i))^2).val * S.word l ^ 8 := by
  let f : S.K i →* G := (S.face i).ker.subtype
  have m : ∀ z, S.word l * f z = f (S.act i (S.word l) z) * S.word l := by
    intro z
    change S.word l * z.val = S.word l * z.val * (S.word l)⁻¹ * S.word l
    group
  exact eighth _ f _ m (first S i) (stop S i 4 l h) (first_four S i p)

theorem three [Fintype ι] (hc : Fintype.card ι ≤ 3) (p : ∀ i, S.letter i ^ 4 = 1)
    (l : List ι) : S.word l ^ 8 = 1 := by
  induction l with
  | nil => rw [Frame.word,one_pow]
  | cons i l ih =>
    rw [collect8 S i l (by omega) (p i),stop S i 3 l hc,one_pow,ih,mul_one]
    rfl

end Barratt.Cohen
