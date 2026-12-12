import Barratt.AS.Near

/-! Projection to a single degree commutes with the differential, with
the expected shift of the number of vertices. -/
namespace Barratt.AS
variable {X R : Type} [AddCommGroup R]
open Set Filter Topology

def part (n : ℕ) (u : Co X R) : Co X R := fun l => if l.length = n then u l else 0
theorem part_len (n : ℕ) (u : Co X R) : Len n (part n u) :=
  fun _ h => if_neg h
theorem Len.part {n : ℕ} {u : Co X R} (h : Len n u) : AS.part n u = u := by
  funext l
  unfold AS.part
  split
  · rfl
  · exact (h _ ‹_›).symm

theorem part_sub (n : ℕ) (u v : Co X R) : part n (u-v) = part n u - part n v := by
  funext l
  by_cases h : l.length = n <;> simp [part,h]

theorem d_part (n : ℕ) (u : Co X R) : d (part n u) = part (n+1) (d u) := by
  funext l
  by_cases hl : l.length = n+1
  · rw [show part (n+1) (d u) l = d u l from if_pos hl]
    induction l generalizing n u with
    | nil => simp at hl
    | cons x l ih =>
      have he : l.length = n := Nat.succ.inj hl
      rw [d_cons,d_cons,show part n u l = u l from if_pos he]
      cases n with
      | zero => rw [List.eq_nil_of_length_eq_zero he]; rfl
      | succ n =>
        have e : front x (part (n+1) u) = part n (front x u) := by
          funext z
          simp [part]
        rw [e,ih n _ he]
  · rw [(part_len n u).d _ hl,(part_len _ _ _ hl)]

variable [TopologicalSpace X] {u : Co X R} {n : ℕ}

theorem Null.part (hu : Null u) (n : ℕ) : Null (AS.part n u) := by
  intro x
  obtain ⟨S,hS,hs⟩ := hu x
  exact ⟨S,hS,fun l hl => by simp [AS.part,hs l hl]⟩

theorem Exact.primitive (he : Exact u) (hl : Len (n+1) u) :
    ∃ v, Len n v ∧ Null (u - AS.d v) := by
  obtain ⟨w,hw⟩ := he
  refine ⟨part n w,part_len _ _,?_⟩
  have h := hw.part (n+1)
  rwa [part_sub,hl.part,← d_part] at h

/-- A based representative of any reduced class can be taken zero in
a neighborhood of a chosen point. -/
theorem Closed.based (hu : Closed u) (x : X) :
    ∃ v, Closed v ∧ Germ x v ∧ Exact (u-v) := by
  let v := u - d (front x u)
  have he : Exact (u-v) := by simpa [v] using Exact.d (front x u)
  refine ⟨v,hu.sub (Exact.d _).closed,?_,he⟩
  obtain ⟨S,hS,hs⟩ := hu x
  exact ⟨S,hS,fun l hl => hs (x::l) (List.forall_mem_cons.mpr ⟨mem_of_mem_nhds hS,hl⟩)⟩

/-- Primitives of cochains supported away from a point can also be chosen
to vanish near that point, even when the primitive has degree zero. -/
theorem Exact.based_primitive (he : Exact u) {x : X} (hx : Germ x u) :
    ∃ v, Germ x v ∧ Null (u - AS.d v) := by
  obtain ⟨w,hw⟩ := he
  have h : Germ x (AS.d w) := by simpa using hx.sub (hw x)
  obtain ⟨S,hS,hs⟩ := h
  refine ⟨w - AS.d (front x w),⟨S,hS,?_⟩,?_⟩
  · exact fun l hl => hs (x::l) (List.forall_mem_cons.mpr ⟨mem_of_mem_nhds hS,hl⟩)
  · simpa only [d_sub,d_d,sub_zero] using hw

end Barratt.AS
