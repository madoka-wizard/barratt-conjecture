import Barratt.Cohen.Collect
import Mathlib.Data.Fin.VecNotation
import Barratt.Samelson.Cohen

/-! The three differences distribute over the three letters.
Every repeated input dies, leaving the six permutations. -/
noncomputable section
namespace Barratt.Cohen

open Height

variable {G ι : Type*} [Group G] (S : Frame ι G) (i : ι)

abbrev D (a : ι) := S.dif i (S.letter a)

theorem product (a b : G) (x : S.K i) :
    S.dif i (a*b) x = S.dif i a x * S.dif i b x * S.dif i a (S.dif i b x) := by
  rw [S.dif_mul, show S.act i b x = x * S.dif i b x from shift _ _, map_mul]
  ac_rfl

theorem vanish (a : ι) (x : S.K i) (h : S.face a x.val = 1) :
    D S i a x = 1 := by
  apply Subtype.ext
  rw [Frame.val_dif,(S.comm a _ _ (S.zero a) h).eq]
  change x.val * S.letter a * (S.letter a)⁻¹ * x.val⁻¹ = 1
  group

theorem drops (a : ι) (x : S.K i) :
    S.face a (D S i a x).val = 1 := by
  rw [Frame.val_dif,map_mul,map_mul,map_mul,map_inv,map_inv,S.zero]
  group

theorem keeps (a b : ι) (x : S.K i) (h : S.face a x.val = 1) :
    S.face a (D S i b x).val = 1 := by
  rw [Frame.val_dif,map_mul,map_mul,map_mul,map_inv,map_inv,h]
  group

theorem twice (a : ι) (x : S.K i) :
    D S i a (D S i a x) = 1 := vanish _ _ _ _ (drops _ _ _ _)

theorem repeats3 (a b : ι) (x : S.K i) :
    D S i a (D S i b (D S i a x)) = 1 := vanish _ _ _ _ (keeps _ _ _ _ _ (drops _ _ _ _))

theorem repeats4 (a b c : ι) (x : S.K i) :
    D S i a (D S i b (D S i c (D S i a x))) = 1 :=
  vanish _ _ _ _ (keeps _ _ _ _ _ (keeps _ _ _ _ _ (drops _ _ _ _)))

def chain (x : S.K i) (b c d : ι) :=
  D S i d (D S i c (D S i b x))

def block (x : S.K i) (b c d : ι) := chain S i x b c d * chain S i x b d c

set_option maxHeartbeats 2500000 in
theorem six (b c d : ι) (x : S.K i) :
    (S.dif i (S.word [b,c,d]))^[3] x =
      block S i x b c d * block S i x c b d * block S i x d b c := by
  simp only [Frame.word,mul_one,Function.iterate_succ_apply,Function.iterate_zero_apply]
  simp only [product, map_mul, twice,repeats3,repeats4,map_one,mul_one,one_mul,block,chain,D]
  ac_rfl

def trim (b c d : ι) : Frame (Fin 3) G where
  face j := S.face (![b,c,d] j)
  comm j := S.comm (![b,c,d] j)
  letter j := S.letter (![b,c,d] j)
  zero j := S.zero (![b,c,d] j)

theorem residual (b c d : ι) (p : ∀ j, S.letter j ^ 4 = 1) :
    S.word [b,c,d] ^ 8 = 1 :=
  three (trim S b c d) (by decide) (fun j => p (![b,c,d] j)) [0,1,2]

end Barratt.Cohen

end

/-! The face kernels imply the Jacobi identity needed for the
three pairings. We use the left nested commutator convention. -/
noncomputable section
namespace Barratt.Cohen

open Height
open scoped commutatorElement

variable {G ι : Type*} [Group G] (S : Frame ι G) (a b c d : ι)

theorem frame_relations : Relations (S.letter a) (S.letter b) (S.letter c) (S.letter d) := by
  constructor
  · apply S.comm a <;> simp [S.zero]
  · apply S.comm a <;> simp [S.zero,L]
  · apply S.comm a <;> simp [S.zero,L]
  · apply S.comm a <;> simp [S.zero,L]
  · apply S.comm a <;> simp [S.zero]
  · apply S.comm c <;> simp [S.zero,L]
  · apply S.comm c <;> simp [S.zero]
  · apply S.comm d <;> simp [S.zero]
  · apply S.comm a <;> simp [S.zero,L]

def bracket (g : G) : S.K a →* S.K a := ((S.dif a g)⁻¹)

theorem val_bracket (g : G) (x : S.K a) : (bracket S a g x).val = ⁅x.val,g⁆ := by
  change (g * x.val * g⁻¹ * x.val⁻¹)⁻¹ = _
  rw [← commutatorElement_inv,commutatorElement_def]

def nested := bracket S a (S.letter d)
  (bracket S a (S.letter c) (bracket S a (S.letter b) (first S a)))

theorem val_nested :
    (nested S a b c d).val = L (S.letter a) (S.letter b) (S.letter c) (S.letter d) := by
  simp only [nested,val_bracket]
  rfl

theorem nested_inv : chain S a (first S a) b c d = (nested S a b c d)⁻¹ := by
  have E (g : G) (x : S.K a) : bracket S a g x = (S.dif a g x)⁻¹ := rfl
  simp only [nested,E,map_inv,inv_inv,chain,D]

theorem nested_four (h : S.letter a ^ 4 = 1) : nested S a b c d ^ 4 = 1 := by
  unfold nested
  rw [← map_pow,← map_pow,← map_pow,first_four S a h,map_one,map_one,map_one]

def pairing := nested S a b c d * (nested S a b d c)⁻¹

theorem val_pairing :
    (pairing S a b c d).val = M (S.letter a) (S.letter b) (S.letter c) (S.letter d) := by
  change (nested S a b c d).val * (nested S a b d c).val⁻¹ = _
  rw [val_nested,val_nested,(frame_relations S a b c d).jacobi]

theorem pairing_four (h : S.letter a ^ 4 = 1) : pairing S a b c d ^ 4 = 1 := by
  rw [pairing,mul_pow,inv_pow,nested_four S _ _ _ _ h,nested_four S _ _ _ _ h,inv_one,mul_one]

theorem inverse_square {x : G} (h : x^4 = 1) : x⁻¹^2 = x^2 := by
  rw [inv_pow]
  exact inv_eq_of_mul_eq_one_right (by rw [← pow_add];exact h)

theorem paired (h : S.letter a ^ 4 = 1) :
    block S a (first S a) b c d ^ 2 = pairing S a b c d ^ 2 := by
  rw [block,nested_inv,nested_inv,pairing,mul_pow,mul_pow,
    inverse_square (nested_four S _ _ _ _ h)]

end Barratt.Cohen

end

/-! Eighth power formula in the group on four letters. The
permutations use 1234, 1324 and 1423 as in the paper. -/
noncomputable section
namespace Barratt.Cohen

open Height

variable {G ι : Type*} [Group G]

def twoL (a b c d : G) := L a b c d * L a b d c
def sumL (a b c d : G) := twoL a b c d * twoL a c b d * twoL a d b c
def sumM (a b c d : G) := M a b c d * M a c b d * M a d b c

variable (S : Frame ι G) (a b c d : ι)

def nestings := nested S a b c d * nested S a b d c
def allSix := nestings S a b c d * nestings S a c b d * nestings S a d b c
def allThree := pairing S a b c d * pairing S a c b d * pairing S a d b c

theorem val_nestings :
    (nestings S a b c d).val = twoL (S.letter a) (S.letter b) (S.letter c) (S.letter d) := by
  change (nested S a b c d).val * (nested S a b d c).val = _
  rw [val_nested,val_nested,twoL]

theorem val_six :
    (allSix S a b c d).val = sumL (S.letter a) (S.letter b) (S.letter c) (S.letter d) := by
  change (nestings S a b c d).val * (nestings S a c b d).val * (nestings S a d b c).val = _
  rw [val_nestings,val_nestings,val_nestings,sumL]

theorem val_three :
    (allThree S a b c d).val = sumM (S.letter a) (S.letter b) (S.letter c) (S.letter d) := by
  change (pairing S a b c d).val * (pairing S a c b d).val * (pairing S a d b c).val = _
  rw [val_pairing,val_pairing,val_pairing,sumM]

theorem order_sumM (h : S.letter a ^ 4 = 1) :
    sumM (S.letter a) (S.letter b) (S.letter c) (S.letter d) ^ 4 = 1 := by
  have P : allThree S a b c d ^ 4 = 1 := by
    simp only [allThree,mul_pow,pairing_four S a _ _ _ h,one_mul]
  let p : S.K a →* G := (S.face a).ker.subtype
  rw [← val_three]
  change p (allThree S a b c d) ^ 4 = 1
  rw [← map_pow,P,map_one]

theorem exchange (h : S.letter a ^ 4 = 1) :
    nestings S a b c d ^ 2 = pairing S a b c d ^ 2 := by
  rw [nestings,pairing,mul_pow,mul_pow,inverse_square (nested_four S _ _ _ _ h)]

theorem doubles (h : S.letter a ^ 4 = 1) :
    sumL (S.letter a) (S.letter b) (S.letter c) (S.letter d) ^ 2 =
    sumM (S.letter a) (S.letter b) (S.letter c) (S.letter d) ^ 2 := by
  have E : allSix S a b c d ^ 2 = allThree S a b c d ^ 2 := by
    simp only [allSix,allThree,mul_pow,exchange S a _ _ _ h]
  let p : S.K a →* G := (S.face a).ker.subtype
  rw [← val_three,← val_six]
  change p (allSix S a b c d) ^ 2 = p (allThree S a b c d) ^ 2
  rw [← map_pow,← map_pow,E]

theorem formula [Fintype ι] (hc : Fintype.card ι ≤ 4) (h : ∀ j, S.letter j ^ 4 = 1) :
    S.word [a,b,c,d] ^ 8 = sumM (S.letter a) (S.letter b) (S.letter c) (S.letter d) ^ 2 := by
  rw [collect8 S a _ hc (h a),residual S b c d h,mul_one,six,← val_three]
  let p : S.K a →* G := (S.face a).ker.subtype
  have E : (block S a (first S a) b c d * block S a (first S a) c b d *
      block S a (first S a) d b c) ^ 2 = allThree S a b c d ^ 2 := by
    simp only [allThree,mul_pow,paired S a _ _ _ (h a)]
  rw [E]
  exact map_pow p _ _

end Barratt.Cohen

end
