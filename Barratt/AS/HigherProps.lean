import Barratt.AS.Bock.Basic
import Barratt.AS.Cup.Delta

section

/-! Signs and Leibniz rule for the external cochain product. -/
namespace Barratt.AS

variable {X Y R S : Type} [Ring R] [Ring S]

theorem twist_apply (u : Co X R) (l : List X) :
    twist u l = if l.length % 2 = 0 then -u l else u l := by
  induction l generalizing u with
  | nil => rfl
  | cons x l ih =>
    rw [twist,ih,List.length_cons,front_apply]
    split_ifs <;> first | rfl | exact neg_neg _ | omega

theorem Len.twist_even {n : ℕ} {u : Co X R} (h : Len (n+1) u) (hn : n % 2 = 0) :
    twist u = u := by
  funext l
  rw [twist_apply]; split
  · rw [h _ (by omega),neg_zero]
  · rfl

theorem Len.twist_odd {n : ℕ} {u : Co X R} (h : Len (n+1) u) (hn : n % 2 = 1) :
    twist u = -u := by
  funext l
  rw [twist_apply,Pi.neg_apply]; split
  · rfl
  · rw [h _ (by omega),neg_zero]

theorem coeff_twist (φ : R →+* S) (u : Co X R) :
    coeff φ (twist u) = twist (coeff φ u) := by
  funext l
  simp only [coeff_apply,twist_apply]
  split <;> simp

theorem twist_sub (u v : Co X R) : twist (u-v) = twist u - twist v := by
  funext l
  simp only [twist_apply,Pi.sub_apply]
  split <;> abel

theorem twist_pull (f : X → Y) (u : Co Y R) : twist (pull f u) = pull f (twist u) := by
  funext l
  simp only [twist_apply,pull_apply,List.length_map]

theorem d_cross (u : Co X R) (v : Co Y R) (hu : u [] = 0) (hv : v [] = 0) :
    d (cross u v) = cross (d u) v + cross (twist u) (d v) := by
  unfold cross
  rw [d_cup _ _ (show pull (Prod.snd : X × Y → Y) v [] = 0 from hv),
    show pull (Prod.fst : X × Y → X) u [] = 0 from hu,scale_zero,sub_zero,d_pull,d_pull,twist_pull]

theorem cross_sub (u : Co X R) (v w : Co Y R) :
    cross u (v-w) = cross u v - cross u w :=
  cup_sub_right (pull Prod.fst u) (pull Prod.snd v) (pull Prod.snd w)

theorem nsmul_cross (u : Co X R) (v : Co Y R) (n : ℕ) :
    cross (n • u) v = n • cross u v :=
  cup_left_nsmul (pull Prod.fst u) (pull Prod.snd v) _

theorem cross_nsmul (u : Co X R) (v : Co Y R) (n : ℕ) :
    cross u (n • v) = n • cross u v := by rw [cross_slide,nsmul_cross]

theorem zero_cross (v : Co Y R) : cross (0 : Co X R) v = 0 := by
  rw [cross,pull_zero,zero_cup]

theorem cross_zero (u : Co X R) : cross u (0 : Co Y R) = 0 := by
  rw [cross,pull_zero,cup_zero]

theorem neg_cross (u : Co X R) (v : Co Y R) : cross (-u) v = -cross u v := by
  rw [cross,pull_neg,cup_neg]; rfl

theorem cross_neg (u : Co X R) (v : Co Y R) : cross u (-v) = -cross u v := by
  simpa only [zero_sub,cross_zero] using cross_sub u 0 v

variable [TopologicalSpace X] [TopologicalSpace Y] {u v : Co X R} {a b : Co Y R}

theorem Germ.twist {x : X} (h : Germ x u) : Germ x (AS.twist u) := by
  obtain ⟨S,hS,hs⟩ := h
  exact ⟨S,hS,fun l hl => by simp [twist_apply,hs l hl]⟩

theorem Null.twist (h : Null u) : Null (AS.twist u) := fun x => (h x).twist

theorem Null.cross_right (h : Null a) (w : Co X R) : Null (cross w a) :=
  (h.pull continuous_snd).cup_right _

theorem Null.cross_congr (h : Null (u-v)) (k : Null (a-b)) : Null (cross u a - cross v b) := by
  have e := h.cross_left a
  have f := k.cross_right v
  rw [sub_cross] at e
  rw [cross_sub] at f
  exact e.chain f

end Barratt.AS

end

section

/-! The signed commutator of two cup products, with the second
argument kept fixed. Only vanishing on a given set is needed. -/
namespace Barratt.AS

variable {X R : Type} [Ring R] {n : ℕ} {S : Set X} {u v : Co X R}

theorem Van.twist (h : Van S u) : Van S (AS.twist u) := by
  intro l hl; simp [twist_apply,h l hl]

theorem d_twist (u : Co X R) : d (twist u) = - twist (d u) := by
  funext l
  induction l generalizing u with
  | nil => simp [twist_apply]
  | cons x l ih =>
    rw [d_cons,front_twist,d_neg,Pi.neg_apply,ih,Pi.neg_apply,neg_neg]
    change _ = - -twist (front x (d u)) l
    rw [neg_neg,front_d,twist_sub]; rfl

theorem Van.front (h : Van S u) {x : X} (hx : x ∈ S) : Van S (AS.front x u) :=
  fun _ hl => h _ (List.forall_mem_cons.mpr ⟨hx,hl⟩)

theorem Van.zero (S : Set X) : Van S (0 : Co X R) := fun _ _ => rfl

theorem Len.nil (h : Len (n+1) u) : u [] = 0 := h [] (by simp)

theorem Len.d_front_zero (h : Len 1 u) (x : X) :
    AS.d (AS.front x u) = vertex (fun _ => u [x]) := by
  funext l
  rcases l with _|⟨y,_|⟨z,l⟩⟩
  · rfl
  · rw [d_cons,d_nil,sub_zero]; rfl
  · exact (h.front x).d _ (by simp)

theorem roll (u : Co X R) (n : ℕ) (h : u [] = 0) : (twist^[n]) u [] = 0 := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply',twist_apply,ih]; simp

theorem Van.roll (h : Van S u) (n : ℕ) : Van S ((AS.twist^[n]) u) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.twist

theorem Van.d_roll (h : Van S (AS.d u)) (n : ℕ) : Van S (AS.d ((AS.twist^[n]) u)) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply',d_twist]; exact ih.twist.neg

def commCup (n : ℕ) (u v : Co X R) := cup u v - cup ((twist^[n]) v) u

theorem commCup_nil (n : ℕ) (u v : Co X R) : commCup n u v [] = 0 := sub_self _

theorem commCup_sub (n : ℕ) (u w v : Co X R) :
    commCup n (u-w) v = commCup n u v - commCup n w v := by
  rw [commCup,commCup,commCup,cup_sub,cup_sub_right,sub_sub_sub_comm]

theorem Van.comm_left (h : Van S u) (n : ℕ) (v : Co X R) : Van S (commCup n u v) :=
  (h.cup_left _).sub (h.cup_right _)

theorem Van.comm_right (h : Van S v) (n : ℕ) (u : Co X R) : Van S (commCup n u v) :=
  (h.cup_right _).sub ((h.roll n).cup_left _)

theorem commCup_d (n : ℕ) (hu : u [] = 0) (hv : v [] = 0) (h : Van S (d v)) :
    Van S (commCup (n+1) (d u) v - d (commCup n u v)) := by
  unfold commCup
  rw [Function.iterate_succ_apply',d_sub,d_cup _ _ hv,d_cup _ _ hu,hu,roll v n hv,
    scale_zero,scale_zero,sub_zero,sub_zero]
  have e := ((h.d_roll n).cup_left u).sub (h.cup_right (twist u))
  convert e using 1
  abel

end Barratt.AS

namespace Barratt.AS
variable {X R : Type} [CommRing R]

theorem cup_vertex_constant (v : Co X R) (c : R) (x : X) (l : List X) :
    cup v (vertex (fun _ => c)) (x::l) = v (x::l) * c := by
  induction l generalizing x v with
  | nil => rw [cup_cons,cup_nil,add_zero]; rfl
  | cons y l ih =>
    rw [cup_cons,show vertex (fun _ : X => c) (x::y::l) = 0 from rfl,mul_zero,zero_add,ih]
    rfl

theorem commCup_const (v : Co X R) (c : R) :
    commCup 0 (vertex (fun _ => c)) v = 0 := by
  funext l
  cases l with
  | nil => exact commCup_nil _ _ _
  | cons x l =>
    rw [commCup,Pi.sub_apply,Function.iterate_zero_apply,vertex_cup,cup_vertex_constant,
      mul_comm,sub_self]; rfl

end Barratt.AS

end

/-! Working modulo exact cochains for general domains. All equations
in the quotient can be turned back into explicit primitives. -/
noncomputable section
namespace Barratt.AS

abbrev Value (X R : Type) [TopologicalSpace X] [Ring R] := Co X R ⧸ exactSub X R

variable {X Y Z R : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [Ring R]

def value : Co X R →+ Value X R := QuotientAddGroup.mk' _

theorem eq_value {u v : Co X R} : value u = value v ↔ Exact (u-v) :=
  QuotientAddGroup.eq_iff_sub_mem

theorem zero_value {u : Co X R} : value u = 0 ↔ Exact u := QuotientAddGroup.eq_zero_iff _

theorem Null.eq_value {u v : Co X R} (h : Null (u-v)) : value u = value v :=
  AS.eq_value.mpr h.exact

def pullHom (f : C(X,Y)) : Co Y R →+ Co X R where
  toFun := pull f
  map_zero' := rfl
  map_add' := fun _ _ => rfl

def back (f : C(X,Y)) : Value Y R →+ Value X R :=
  QuotientAddGroup.lift _ (value.comp (pullHom f)) (fun _ hu =>
    AddMonoidHom.mem_ker.mpr (zero_value.mpr (Exact.pull hu f.continuous)))

theorem back_value (f : C(X,Y)) (u : Co Y R) : back f (value u) = value (pull f u) := rfl

theorem back_comp (f : C(X,Y)) (g : C(Y,Z)) (u : Co Z R) :
    back f (back g (value u)) = back (g.comp f) (value u) := by
  rw [back_value,back_value,pull_pull]; rfl

theorem Closed.back [CompactSpace X] {u : Co Y R} (hu : Closed u)
    {f g : C(X,Y)} (h : f.Homotopic g) : AS.back f (value u) = AS.back g (value u) :=
  eq_value.mpr (hu.homotopic h.symm)

theorem back_const {f : C(X,Y)} {b : Y} (hf : ∀ x, f x = b) {u : Co Y R}
    (hu : Closed u) : back f (value u) = 0 := by
  rw [back_value,show ⇑f = fun _ => b from funext hf]
  exact zero_value.mpr (hu.constant _)

end Barratt.AS

end

section

/-! Locality, symmetry up to coboundary and invariance of Steenrod
squares under a change of cocycle. -/
namespace Barratt.AS
variable {X : Type}
variable {u v w z : Co X F₂} {S : Set X}

theorem Van.higher_both (h : Van S u ∨ Van S v) (i : ℕ) : Van S (higher i u v) := by
  intro l hl
  induction l generalizing i u v with
  | nil => exact higher_nil _ _ _
  | cons x l ih =>
    cases i with
    | zero =>
      rw [higher_zero]
      exact h.elim (fun a => a.cup_left _ _ hl) (fun b => b.cup_right _ _ hl)
    | succ i =>
      obtain ⟨hx,hh⟩ := List.forall_mem_cons.mp hl
      rw [higher_cons,ih (.imp (fun a => a.front hx) (fun b => b.front hx) h.symm) i hh,
        ih (.imp (fun a => a.front hx) id h) (i+1) hh,add_zero]

variable [TopologicalSpace X] {x : X}

theorem Germ.higher_left (h : Germ x u) (v : Co X F₂) (i : ℕ) : Germ x (higher i u v) := by
  obtain ⟨S,hS,hs⟩ := h
  exact ⟨S,hS,Van.higher_both (.inl hs) i⟩

theorem Germ.higher_right (h : Germ x v) (u : Co X F₂) (i : ℕ) : Germ x (higher i u v) := by
  obtain ⟨S,hS,hs⟩ := h
  exact ⟨S,hS,Van.higher_both (.inr hs) i⟩

theorem Null.higher_left (h : Null u) (v : Co X F₂) (i : ℕ) : Null (higher i u v) :=
  fun x => (h x).higher_left _ _

theorem Null.higher_right (h : Null v) (u : Co X F₂) (i : ℕ) : Null (higher i u v) :=
  fun x => (h x).higher_right _ _

theorem Null.higher_congr (h : Null (u-v)) (k : Null (w-z)) (i : ℕ) :
    Null (higher i u w - higher i v z) := by
  have a := h.higher_left w i
  have b := k.higher_right v i
  rw [sub_two,higher_add,← sub_two] at a
  rw [sub_two,higher_right_add,← sub_two] at b
  exact a.chain b

variable [Nonempty X]

theorem Closed.higher (h : Closed u) (i : ℕ) : Closed (AS.higher i u u) := by
  unfold Closed
  rw [d_square _ _ h.nil]
  exact (Null.higher_left h _ _).add (Null.higher_right h _ _)

omit [Nonempty X] in
theorem Closed.interchange (h : Closed u) (k : Closed v) (i : ℕ) :
    Exact (AS.higher i u v + AS.higher i v u) := by
  refine ⟨AS.higher (i+1) u v,?_⟩
  rw [d_higher,← sub_sub,← sub_sub,sub_self,zero_sub]
  exact (Null.higher_left h _ _).neg.sub (Null.higher_right k _ _)

omit [Nonempty X] in
theorem square_add (h : Closed u) (k : Closed v) (i : ℕ) :
    value (higher i (u+v) (u+v)) = value (higher i u u) + value (higher i v v) := by
  have e := zero_value.mpr (h.interchange k i)
  rw [higher_add,higher_right_add,higher_right_add,add_assoc,← add_assoc (higher i u v),
    map_add,map_add,e,zero_add]

omit [Nonempty X] in
theorem square_boundary (h : u [] = 0) (i : ℕ) : Exact (higher i (d u) (d u)) := by
  cases i with
  | zero =>
    have e := d_low u (d u) h rfl
    rw [d_d,higher_right_zero,add_zero] at e
    rw [← e]; exact Exact.d _
  | succ i =>
    have e := d_higher u (d u) i
    rw [d_d,higher_right_zero,add_zero,add_comm (higher i u (d u)),← d_square _ _ h] at e
    have a := (Exact.d (higher (i+1) u (d u))).sub (Exact.d (higher i u u))
    rw [e,add_sub_cancel_left] at a
    exact a

omit [Nonempty X] in
theorem Exact.higher (h : Exact u) (hb : Germ x u) (i : ℕ) : Exact (AS.higher i u u) := by
  obtain ⟨v,hv,he⟩ := h.based_primitive hb
  exact (he.higher_congr he i).exact.iff_of_sub.mpr (square_boundary hv.nil i)

omit [Nonempty X] in
theorem square_congr (hu : Closed u) (hv : Closed v) (h : Exact (u-v))
    (h₀ : Germ x (u-v)) (i : ℕ) : value (higher i u u) = value (higher i v v) := by
  have e := zero_value.mpr (h.higher h₀ i)
  rw [sub_two,square_add hu hv] at e
  have hn : -value (higher i v v) = value (higher i v v) := by rw [← map_neg,neg_two]
  exact (eq_neg_of_add_eq_zero_left e).trans hn

end Barratt.AS

end
