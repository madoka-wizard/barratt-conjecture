import Barratt.AS.Cup.Basic
import Barratt.AS.Degree

/-! Associativity, supports, and the product on cocycles. -/
namespace Barratt.AS
open Filter Set Topology

variable {X R : Type} [Ring R]

theorem cup_add (u v w : Co X R) : cup (u+v) w = cup u w + cup v w := by
  rw [← sub_eq_iff_eq_add,← cup_sub,add_sub_cancel_right]

theorem cup_scale (a : R) (u v : Co X R) :
    cup (scale a u) v = scale a (cup u v) := by
  funext l
  induction l generalizing u with
  | nil => simp
  | cons x l ih =>
    have h : front x (scale a u) = scale a (front x u) := rfl
    rw [cup_cons,h,ih]
    simp [cup_cons,mul_add,mul_assoc]

theorem cup_assoc (u v w : Co X R) :
    cup (cup u v) w = cup u (cup v w) := by
  funext l
  induction l generalizing u with
  | nil => rfl
  | cons x l ih =>
    rw [cup_cons,front_cup,cup_add,cup_scale,Pi.add_apply,ih,cup_cons u]
    simp [cup_cons,mul_assoc,mul_add,add_assoc]

theorem cup_len_aux (m n : ℕ) {u v : Co X R} (hu : Len (m+1) u) (hv : Len (n+1) v) :
    Len (m+n+1) (cup u v) := by
  intro l
  induction l generalizing m u with
  | nil => exact fun _ => rfl
  | cons x l ih =>
    intro h
    rw [cup_cons]
    cases m with
    | zero =>
      have hz : cup (front x u) v l = 0 := by
        cases l with
        | nil => rfl
        | cons z l =>
          have he : front z (front x u) = 0 :=
            funext fun t => hu (x::z::t) (by simp)
          rw [cup_cons,he,front_apply,hu _ (by simp),zero_mul,zero_cup]; simp
      rw [hz,hv _ (by simpa only [zero_add] using h),mul_zero,add_zero]
    | succ m =>
      have hn : l.length ≠ m+n+1 := by simp only [List.length_cons] at h; omega
      rw [hu [x] (by simp),zero_mul,zero_add,ih m (hu.front x) hn]

variable {u v : Co X R} {S : Set X}

theorem Van.cup_left (h : Van S u) (v : Co X R) : Van S (cup u v) := by
  intro l hl
  exact (cup_congr u v (a := 0) (b := v) (fun s hs => h s fun x hx => hl _ (hs _ hx))
    (fun _ _ => rfl)).trans (by rw [zero_cup];rfl)

theorem Van.cup_right (h : Van S v) (u : Co X R) : Van S (cup u v) := by
  intro l hl
  exact (cup_congr u v (a := u) (b := 0) (fun _ _ => rfl)
    (fun s hs => h s fun x hx => hl _ (hs _ hx))).trans (by rw [cup_zero];rfl)

variable [TopologicalSpace X] {x : X}

theorem Germ.cup_left (h : Germ x u) (v : Co X R) : Germ x (cup u v) := by
  obtain ⟨S,hS,hs⟩ := h
  exact ⟨S,hS,hs.cup_left _⟩

theorem Germ.cup_right (h : Germ x v) (u : Co X R) : Germ x (cup u v) := by
  obtain ⟨S,hS,hs⟩ := h
  exact ⟨S,hS,hs.cup_right _⟩

theorem Null.cup_left (h : Null u) (v : Co X R) : Null (cup u v) :=
  fun x => (h x).cup_left v
theorem Null.cup_right (h : Null v) (u : Co X R) : Null (cup u v) :=
  fun x => (h x).cup_right u

theorem Germ.nil (h : Germ x u) : u [] = 0 := by
  obtain ⟨S,_,hs⟩ := h
  exact hs [] (by simp)

theorem Closed.nil [Nonempty X] (h : Closed u) : u [] = 0 := by
  let x := Classical.arbitrary X
  obtain ⟨S,hS,hs⟩ := h x
  simpa only [d_cons,d_nil,sub_zero] using hs [x] (by simp [mem_of_mem_nhds hS])

omit [TopologicalSpace X] in
theorem scale_zero (v : Co X R) : scale 0 v = 0 := funext fun _ => zero_mul _

theorem Closed.cup_closed [Nonempty X] (hu : Closed u) (hv : Closed v) :
    Closed (cup u v) := by
  unfold Closed
  rw [d_cup _ _ hv.nil,hu.nil,scale_zero,sub_zero]
  exact (Null.cup_left hu v).add (Null.cup_right hv _)

theorem exact_cup_left [Nonempty X] (he : Exact u) (hx : Germ x u) (hv : Closed v) :
    Exact (cup u v) := by
  obtain ⟨w,hw,h⟩ := he.based_primitive hx
  refine ⟨cup w v,?_⟩
  rw [d_cup _ _ hv.nil,hw.nil,scale_zero,sub_zero,← sub_sub,← cup_sub]
  exact (h.cup_left v).sub (Null.cup_right hv _)

end Barratt.AS
