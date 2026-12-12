import Barratt.Height.Collect
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-! Each letter is killed by one face with abelian kernel. Repeated
commutators acquire an additional face at each nontrivial step. -/
noncomputable section
namespace Barratt.Height

variable {G ι : Type*} [Group G]

structure Frame (ι G : Type*) [Group G] where
  face : ι → G →* G
  comm : ∀ i x y, face i x = 1 → face i y = 1 → Commute x y
  letter : ι → G
  zero : ∀ i, face i (letter i) = 1

namespace Frame
variable (S : Frame ι G) (i : ι)

def K := (S.face i).ker

instance : CommGroup (S.K i) :=
  { (inferInstance : Group (S.K i)) with
    mul_comm := fun x y => Subtype.ext (S.comm i x.val y.val x.property y.property) }

def act (g : G) : S.K i →* S.K i where
  toFun x := ⟨g * x.val * g⁻¹, by
    have e : S.face i x.val = 1 := x.property
    change S.face i _ = 1
    rw [map_mul,map_mul,e,mul_one,map_inv,mul_inv_cancel]⟩
  map_one' := Subtype.ext (show g * 1 * g⁻¹ = 1 by group)
  map_mul' x y := Subtype.ext (show g * (x.val * y.val) * g⁻¹ =
    g * x.val * g⁻¹ * (g * y.val * g⁻¹) by group)

def dif (g : G) := delta (S.act i g)

theorem val_dif (g : G) (x : S.K i) :
    (S.dif i g x).val = g * x.val * g⁻¹ * x.val⁻¹ := rfl

theorem dif_mul (a b : G) (x : S.K i) :
    S.dif i (a*b) x = S.dif i a (S.act i b x) * S.dif i b x := by
  apply Subtype.ext
  change (a*b) * x.val * (a*b)⁻¹ * x.val⁻¹ =
    (a * (b*x.val*b⁻¹) * a⁻¹ * (b*x.val*b⁻¹)⁻¹) * (b*x.val*b⁻¹*x.val⁻¹)
  group

def word : List ι → G
  | [] => 1
  | j :: l => S.letter j * word l

def Ready (s : Finset ι) (x : S.K i) := ∀ j ∉ s, S.face j x.val = 1

theorem act_ready (g : G) {s : Finset ι} {x : S.K i} (h : S.Ready i s x) :
    S.Ready i s (S.act i g x) := by
  intro j hj
  change S.face j (g*x.val*g⁻¹) = 1
  rw [map_mul,map_mul,h j hj,mul_one,map_inv,mul_inv_cancel]

theorem dif_erase [DecidableEq ι] (j : ι) {s : Finset ι} {x : S.K i}
    (h : S.Ready i s x) : S.Ready i (s.erase j) (S.dif i (S.letter j) x) := by
  intro t ht
  rw [val_dif,map_mul,map_mul,map_mul,map_inv,map_inv]
  by_cases a : t = j
  · subst t
    rw [S.zero]; group
  · rw [h t (fun h' => ht (Finset.mem_erase.mpr ⟨a,h'⟩))]; group

theorem dif_dead (j : ι) {s : Finset ι} {x : S.K i} (h : S.Ready i s x) (hj : j ∉ s) :
    S.dif i (S.letter j) x = 1 := by
  apply Subtype.ext
  rw [val_dif,(S.comm j _ _ (S.zero j) (h j hj)).eq]
  change x.val * S.letter j * (S.letter j)⁻¹ * x.val⁻¹ = 1
  group

theorem iter_one {A : Type*} [Group A] (a : A →* A) (k : ℕ) : a^[k] 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,map_one]

theorem iter_mul {A : Type*} [Group A] (a : A →* A) (k : ℕ) (x y : A) :
    a^[k] (x*y) = a^[k] x * a^[k] y := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply',ih,map_mul]

theorem nil (l : List ι) (k : ℕ) (s : Finset ι) (x : S.K i)
    (h : S.Ready i s x) (hk : s.card < k) : (S.dif i (S.word l))^[k] x = 1 := by
  classical
  induction k generalizing s x with
  | zero => omega
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    suffices E : ∀ w, (S.dif i (S.word l))^[k] (S.dif i (S.word w) x) = 1 from E l
    intro w
    induction w with
    | nil =>
      have d : S.dif i (S.word []) x = 1 := by
        apply Subtype.ext
        rw [val_dif,word]
        change 1 * x.val * (1:G)⁻¹ * x.val⁻¹ = 1
        group
      rw [d,iter_one]
    | cons j w hw =>
      rw [word,dif_mul,iter_mul,hw,mul_one]
      have r := S.act_ready i (S.word w) h
      by_cases hj : j ∈ s
      · apply ih (s.erase j) _ (S.dif_erase i j r)
        have := Finset.card_erase_add_one hj
        omega
      · rw [S.dif_dead i j r hj,iter_one]

theorem power_word [Fintype ι] (hc : Fintype.card ι ≤ 5) {r n : ℕ} (H : Bounds r n)
    (u : ∀ j, S.letter j ^ r = 1) (l : List ι) : S.word l ^ n = 1 := by
  classical
  induction l with
  | nil => rw [word,one_pow]
  | cons j l ih =>
    let x : S.K j := ⟨S.letter j,S.zero j⟩
    let p : S.K j →* G := (S.face j).ker.subtype
    have v : ∀ z, S.word l * p z = p (S.act j (S.word l) z) * S.word l := by
      intro z
      change _ * z.val = S.word l * z.val * (S.word l)⁻¹ * S.word l
      group
    have d : S.Ready j (Finset.univ.erase j) x := by
      intro t ht
      have e : t = j := by simpa using ht
      subst t
      exact S.zero _
    have c := Finset.card_erase_add_one (Finset.mem_univ j)
    rw [Finset.card_univ] at c
    exact powers H (S.act j (S.word l)) p (S.word l) v x
      (S.nil j l 5 _ x d (by omega)) (by
        apply Subtype.ext
        change p (x^r) = p 1
        rw [map_pow,map_one]
        exact u j) ih

end Frame

end Barratt.Height
