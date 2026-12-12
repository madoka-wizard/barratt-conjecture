import Barratt.Resolution.Basic

/-! Block decomposition of the free module on an appended list. -/
noncomputable section
namespace Barratt.Steen
open AS

namespace Free
open Space
variable {l f r : Frame} {g : ℕ × ℕ} {u z : Pack}
variable {b : Book} {t d n m a i j k v w N : ℕ}

def leftPart (l : Frame) : Pack →ₗ[F₂] Pack where
  toFun x i := if i < l.length then x i else 0
  map_add' x y := by funext i; by_cases h : i < l.length <;> simp [h]
  map_smul' c x := by funext i; by_cases h : i < l.length <;> simp [h]

def rightPart (l : Frame) : Pack →ₗ[F₂] Pack where
  toFun x i := x (l.length+i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem first_strand (l r : Frame) (hi : i < l.length) :
    strand (l++r) i = strand l i := by rw [strand,List.getElem?_append_left hi]; rfl
theorem last_strand (l r : Frame) (i : ℕ) :
    strand (l++r) (l.length+i) = strand r i := by
  rw [strand,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]; rfl

def projL (l r : Frame) (N : ℕ) : Map (system (l++r)) (system l) N where
  lin _ := leftPart l
  send := by
    intro t x _ h
    apply Action.mem_family.mpr
    intro i
    change (if i < l.length then x i else 0) ∈ (strand l i).part _
    split
    · rename_i e; rw [← first_strand l r e]; exact Action.mem_family.mp h _
    exact Submodule.zero_mem _
  sq := by
    intro t a x _ _
    funext i
    change (if i < l.length then (strand (l++r) i).sq t a (x i) else 0) =
      (strand l i).sq t a (if i < l.length then x i else 0)
    split
    · rename_i e; rw [first_strand l r e]
    rw [map_zero]

def projR (l r : Frame) (N : ℕ) : Map (system (l++r)) (system r) N where
  lin _ := rightPart l
  send := by
    intro t x _ h
    apply Action.mem_family.mpr
    intro i
    rw [← last_strand l r i]
    exact Action.mem_family.mp h _
  sq := by
    intro t a x _ _
    funext i
    change (strand (l++r) (l.length+i)).sq t a (x (l.length+i)) =
      (strand r i).sq t a (x (l.length+i))
    rw [last_strand]

theorem append_mem (h : u ∈ (system l).part t) (r : Frame) :
    u ∈ (system (l++r)).part t := by
  apply Action.mem_family.mpr
  intro i
  by_cases q : i < l.length
  · rw [first_strand l r q]; exact Action.mem_family.mp h i
  rw [outside h (le_of_not_gt q)]
  exact Submodule.zero_mem _

def incL (l r : Frame) (N : ℕ) : Map (system l) (system (l++r)) N where
  lin _ := LinearMap.id
  send _ h := append_mem h r
  sq := by
    intro t a x _ h
    funext i
    change (strand l i).sq t a (x i) = (strand (l++r) i).sq t a (x i)
    by_cases q : i < l.length
    · rw [first_strand l r q]
    rw [outside h (le_of_not_gt q),map_zero,map_zero]

theorem left_of_mem (h : u ∈ (system l).part t) : leftPart l u = u := by
  funext i
  change (if i < l.length then u i else 0) = _
  split
  · rfl
  exact (outside h (by omega)).symm

theorem right_of_mem (h : u ∈ (system l).part t) : rightPart l u = 0 := by
  funext i
  exact outside h (i := l.length+i) (Nat.le_add_right _ _)

theorem left_of_zero (h : rightPart l u = 0) : leftPart l u = u := by
  funext i
  change (if i < l.length then u i else 0) = _
  split
  · rfl
  have g : u (l.length+(i-l.length)) = 0 := congrFun h (i-l.length)
  rw [Nat.add_sub_of_le (by omega)] at g
  exact g.symm

theorem append_exists (hx : u ∈ (system l).part t) (hy : z ∈ (system r).part t) :
    ∃ v ∈ (system (l++r)).part t, leftPart l v = u ∧ rightPart l v = z := by
  let v := fun i => if i < l.length then u i else z (i-l.length)
  refine ⟨v,?_,?_,?_⟩
  · apply Action.mem_family.mpr
    intro i
    by_cases q : i < l.length
    · rw [first_strand l r q,show v i = u i from if_pos q]; exact Action.mem_family.mp hx i
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt q)
    rw [last_strand,show v (l.length+j) = z j by simp [v]]
    exact Action.mem_family.mp hy j
  · funext i
    change (if i < l.length then v i else 0) = u i
    split
    · rename_i h; exact if_pos h
    exact (outside hx (by omega)).symm
  · funext i
    change v (l.length+i) = _
    simp [v]

end Free

end Barratt.Steen

end

/-! The two commuting squares in a horseshoe step. -/
noncomputable section
namespace Barratt.Steen
open AS

variable {U V W : Type} [AddCommGroup U] [Module F₂ U]
  [AddCommGroup V] [Module F₂ V] [AddCommGroup W] [Module F₂ W]
variable {D : Action U} {E : Action V} {F : Action W} {x y : U}
variable {b : Book} {t d n m a i j k v w N : ℕ} {u z : List ℕ}
variable {l r f : Frame} {g : ℕ × ℕ} {u₁ u₂ : Free.Pack}

open Free
variable {ι : Map D E N} {π : Map E F N} {p : Map (system l) D N}
  {q : Map (system r) F N} {y' : V} {z' : W}

def Map.plus (f g : Map D E N) : Map D E N where
  lin t := f.lin t + g.lin t
  send e h := Submodule.add_mem _ (f.send e h) (g.send e h)
  sq e h := by simp only [LinearMap.add_apply,map_add,f.sq e h,g.sq e h]

structure Square (ι : Map D E N) (π : Map E F N) (p : Map (system l) D N)
    (q : Map (system r) F N) where
  mid : Map (system (l++r)) E N
  left : ∀ {t x}, t ≤ N → x ∈ (system l).part t → mid.lin t x = ι.lin t (p.lin t x)
  right : ∀ {t x}, t ≤ N → x ∈ (system (l++r)).part t →
    π.lin t (mid.lin t x) = q.lin t (rightPart l x)

theorem Short.kills (s : Short ι π) (e : t ≤ N) (hx : x ∈ D.part t) :
    π.lin t (ι.lin t x) = 0 := (s.exact e _ (ι.send e hx)).mpr ⟨_,hx,rfl⟩

theorem Short.build (s : Short ι π) (h : Good b N) (p : Map (system l) D N)
    (q : Map (system r) F N) : Nonempty (Square ι π p q) := by
  obtain ⟨v,hv⟩ := π.projective h s.surj q
  refine ⟨((projL l r N).then (p.then ι)).plus ((projR l r N).then v),?_,?_⟩
  · intro t x _ hx
    change ι.lin t (p.lin t (leftPart l x)) + v.lin t (rightPart l x) = _
    rw [left_of_mem hx,right_of_mem hx,map_zero,add_zero]
  · intro t x e hx
    change π.lin t (ι.lin t (p.lin t (leftPart l x)) + v.lin t (rightPart l x)) = _
    have yl : leftPart l x ∈ (system l).part t := (projL l r N).send e hx
    have yr : rightPart l x ∈ (system r).part t := (projR l r N).send e hx
    rw [map_add,s.kills e (p.send e yl),zero_add,hv e _ yr]

namespace Square
variable (c : Square ι π p q)

theorem cancel (s : Short ι π) (hp : p.Onto) (e : t ≤ N)
    (hu : u₁ ∈ (system (l++r)).part t) (hy : y' ∈ E.part t)
    (he : π.lin t y' = q.lin t (rightPart l u₁)) :
    ∃ x ∈ (system (l++r)).part t, c.mid.lin t x = y' ∧ rightPart l x = rightPart l u₁ := by
  have v := Submodule.sub_mem _ hy (c.mid.send e hu)
  obtain ⟨a,ha,ea⟩ := (s.exact e _ v).mp (by rw [map_sub,c.right e hu,he,sub_self])
  obtain ⟨x,hx,ex⟩ := hp e _ ha
  exact ⟨x+u₁,Submodule.add_mem _ (append_mem hx r) hu,by
    rw [map_add,c.left e hx,ex,ea,sub_add_cancel],by rw [map_add,right_of_mem hx,zero_add]⟩

theorem onto (s : Short ι π) (hp : p.Onto) (hq : q.Onto) : c.mid.Onto := by
  intro t e y hy
  obtain ⟨v,hv,ev⟩ := hq e _ (π.send e hy)
  obtain ⟨x,hx,_,ex⟩ := append_exists (Submodule.zero_mem ((system l).part t)) hv
  obtain ⟨a,ha,ea,_⟩ := c.cancel s hp e hx hy (by rw [ex,ev])
  exact ⟨a,ha,ea⟩

def first : Map p.ker c.mid.ker N where
  lin _ := LinearMap.id
  send := by
    intro t x e hx
    rw [Map.mem_ker _ e] at hx ⊢
    exact ⟨append_mem hx.1 r,by rw [LinearMap.id_apply,c.left e hx.1,hx.2,map_zero]⟩
  sq := by
    intro t a x e hx
    exact (incL l r N).sq e ((p.mem_ker (by omega)).mp hx).1

def last : Map c.mid.ker q.ker N where
  lin _ := rightPart l
  send := by
    intro t x e hx
    rw [Map.mem_ker _ e] at hx ⊢
    exact ⟨(projR l r N).send e hx.1,by rw [← c.right e hx.1,hx.2,map_zero]⟩
  sq := by
    intro t a x e hx
    exact (projR l r N).sq e ((c.mid.mem_ker (by omega)).mp hx).1

theorem kernels (s : Short ι π) (hp : p.Onto) : Short c.first c.last := by
  refine ⟨fun _ _ h => h,?_,?_⟩
  · intro t e v hv
    rw [Map.mem_ker _ e] at hv
    obtain ⟨x,hx,_,ex⟩ := append_exists (Submodule.zero_mem ((system l).part t)) hv.1
    obtain ⟨a,ha,ea,r⟩ := c.cancel s hp e hx (Submodule.zero_mem _) (by rw [ex,hv.2,map_zero])
    exact ⟨a,(c.mid.mem_ker e).mpr ⟨ha,ea⟩,r.trans ex⟩
  intro t e y hy
  rw [Map.mem_ker _ e] at hy
  constructor
  · intro eq
    have hl : y ∈ (system l).part t := by
      have g : leftPart l y ∈ (system l).part t := (projL l r N).send e hy.1
      rwa [left_of_zero eq] at g
    refine ⟨y,(p.mem_ker e).mpr ⟨hl,?_⟩,rfl⟩
    exact s.inj e (p.send e hl) ((c.left e hl).symm.trans hy.2)
  · rintro ⟨x,hx,rfl⟩
    exact right_of_mem ((p.mem_ker e).mp hx).1

end Square

end Barratt.Steen

end

/-! Horseshoe lemma with a common degree bound for each group of
generators. -/
noncomputable section
namespace Barratt.Steen
open AS

variable {U V W : Type} [AddCommGroup U] [Module F₂ U]
  [AddCommGroup V] [Module F₂ V] [AddCommGroup W] [Module F₂ W]
variable {D : Action U} {E : Action V} {F : Action W} {x y : U}
variable {b : Book} {t d n m a i j k v w N : ℕ} {u z : List ℕ}
variable {l r f : Frame} {g : ℕ × ℕ} {u₁ u₂ : Free.Pack}

open Free
variable {ι : Map D E N} {π : Map E F N} {p : Map (system l) D N}
  {q : Map (system r) F N} {y' : V} {z' : W}

variable {cs : List (ℕ × ℕ)}

namespace Resolved

theorem zero (e : ∀ t ≤ N, ∀ x ∈ D.part t, x = 0) : Resolved N cs D := by
  induction cs generalizing U with
  | nil => trivial
  | cons c cs ih =>
    rw [Resolved]
    refine ⟨[],by simp [Between],Map.zero _ _ N,?_,ih ?_⟩
    · intro t h y hy
      exact ⟨0,Submodule.zero_mem _,(e t h y hy).symm⟩
    intro t h x hx
    rw [Map.mem_ker _ h] at hx
    exact mem_nil.mp hx.1

theorem horse (h : Good b N) (s : Short ι π) (x : Resolved N cs D)
    (z : Resolved N cs F) : Resolved N cs E := by
  induction cs generalizing U V W with
  | nil => trivial
  | cons c cs ih =>
    rw [Resolved] at x z ⊢
    obtain ⟨l,hl,p,hp,gp⟩ := x
    obtain ⟨r,hr,q,hq,gq⟩ := z
    obtain ⟨k⟩ := s.build h p q
    refine ⟨l++r,?_,k.mid,k.onto s hp hq,ih (k.kernels s hp) gp gq⟩
    intro g hg
    exact (List.mem_append.mp hg).elim (hl g) (hr g)

theorem transport (h : Good b N) (x : Resolved N cs D) (p : Map D E N)
    (onto : p.Onto) (inj : ∀ {t x}, t ≤ N → x ∈ D.part t → p.lin t x = 0 → x = 0) :
    Resolved N cs E := by
  let r := Map.zero E (Action.empty F₂) N
  have empty (t : ℕ) (_ : t ≤ N) (u : F₂) (hu : u ∈ (Action.empty F₂).part t) : u = 0 :=
    (Submodule.mem_bot _).mp hu
  have g : Short p r := by
    refine ⟨inj,?_,?_⟩
    · intro t e y hy; exact ⟨0,Submodule.zero_mem _,(empty t e y hy).symm⟩
    intro t e y hy
    exact ⟨fun _ => onto e y hy,fun _ => rfl⟩
  exact horse h g x (zero empty)

theorem weaken {ds : List (ℕ × ℕ)}
    (p : List.Forall₂ (fun x y : ℕ × ℕ => y.1 ≤ x.1 ∧ x.2 ≤ y.2) cs ds)
    (x : Resolved N cs D) : Resolved N ds D := by
  induction p generalizing U with
  | nil => trivial
  | cons e _ ih =>
    rw [Resolved] at x ⊢
    obtain ⟨l,hl,f,hf,gf⟩ := x
    exact ⟨l,fun g hg => ⟨e.1.trans (hl g hg).1,(hl g hg).2.trans e.2⟩,f,hf,ih gf⟩

end Resolved

end Barratt.Steen

end

/-! Shifting a resolution to start at a higher degree. The bound on
the degrees where exactness is required stays fixed. -/
noncomputable section
namespace Barratt.Steen
open AS

variable {U V W : Type} [AddCommGroup U] [Module F₂ U]
  [AddCommGroup V] [Module F₂ V] [AddCommGroup W] [Module F₂ W]
variable {D : Action U} {E : Action V} {F : Action W} {x y : U}
variable {b : Book} {t d n m a i j k v w N : ℕ} {u z : List ℕ}
variable {l r f : Frame} {g : ℕ × ℕ} {u₁ u₂ : Free.Pack}

open Free
variable {ι : Map D E N} {π : Map E F N} {p : Map (system l) D N}
  {q : Map (system r) F N} {y' : V} {z' : W}

variable {s : ℕ}

theorem shift_part (D : Action U) (e : s ≤ t) :
    (D.shift s).part t = D.part (t-s) := if_pos e

theorem shift_zero (D : Action U) (e : t < s) : (D.shift s).part t = ⊥ :=
  if_neg (by omega)

def up (l : Frame) (s : ℕ) := l.map fun g => (g.1+s,g.2)

theorem part_up (l : Frame) (s t : ℕ) :
    (system (up l s)).part t = ((system l).shift s).part t := by
  ext x
  by_cases e : s ≤ t
  · rw [shift_part _ e,system,system,Action.mem_family,Action.mem_family]
    apply forall_congr'
    intro i
    simp only [strand,up,List.getElem?_map]
    cases h : l[i]? with
    | none => rfl
    | some g =>
      change x i ∈ ((Space.line 64).shift (g.1+s)).part t ↔
        x i ∈ ((Space.line 64).shift g.1).part (t-s)
      by_cases r : g.1+s ≤ t
      · rw [shift_part _ r,shift_part _ (by omega),show t-(g.1+s)=t-s-g.1 by omega]
      · rw [shift_zero _ (by omega),shift_zero _ (by omega)]
  rw [shift_zero _ (by omega),Submodule.mem_bot]
  constructor
  · intro hx
    funext i
    have r := Action.mem_family.mp hx i
    simp only [strand,up,List.getElem?_map] at r
    cases z : l[i]? with
    | none => rw [z] at r; exact (Submodule.mem_bot _).mp r
    | some g =>
      rw [z] at r
      change x i ∈ ((Space.line 64).shift (g.1+s)).part t at r
      rw [shift_zero _ (by omega),Submodule.mem_bot] at r
      exact r
  rintro rfl; exact Submodule.zero_mem _

theorem sq_up (l : Frame) (s t a : ℕ) (x : Pack) :
    (system (up l s)).sq t a x = (system l).sq (t-s) a x := by
  funext i
  change (strand (up l s) i).sq t a (x i) = (strand l i).sq (t-s) a (x i)
  simp only [strand,up,List.getElem?_map]
  cases z : l[i]? with
  | none => rfl
  | some g =>
    change (Space.line 64).sq (t-(g.1+s)) a (x i) = (Space.line 64).sq (t-s-g.1) a (x i)
    rw [show t-(g.1+s)=t-s-g.1 by omega]

def shiftMap (p : Map (system l) D N) (s : ℕ) : Map (system (up l s)) (D.shift s) N where
  lin t := p.lin (t-s)
  send := by
    intro t x e hx
    rw [part_up] at hx
    rcases lt_or_ge t s with a|a
    · rw [shift_zero _ a,Submodule.mem_bot] at hx
      rw [hx,map_zero]
      exact Submodule.zero_mem _
    rw [shift_part _ a] at hx ⊢
    exact p.send (by omega) hx
  sq := by
    intro t a x e hx
    rw [part_up] at hx
    rcases lt_or_ge t s with q|q
    · rw [shift_zero _ q,Submodule.mem_bot] at hx
      simp [hx]
    rw [shift_part _ q] at hx
    rw [sq_up,show t+a-s = t-s+a by omega]
    exact p.sq (by omega) hx

theorem shift_onto (hp : p.Onto) (s : ℕ) : (shiftMap p s).Onto := by
  intro t e x hx
  rw [part_up]
  rcases lt_or_ge t s with q|q
  · rw [shift_zero _ q,Submodule.mem_bot] at hx
    exact ⟨0,Submodule.zero_mem _,by rw [hx,map_zero]⟩
  rw [shift_part _ q] at hx ⊢
  exact hp (by omega) x hx

theorem shift_kernel (p : Map (system l) D N) (s : ℕ) (e : t ≤ N) (x : Pack) :
    x ∈ (shiftMap p s).ker.part t ↔ x ∈ (p.ker.shift s).part t := by
  rw [Map.mem_ker _ e,part_up]
  rcases lt_or_ge t s with q|q
  · rw [shift_zero _ q,shift_zero _ q,Submodule.mem_bot]
    exact ⟨fun h => h.1,by rintro rfl; exact ⟨rfl,map_zero _⟩⟩
  rw [shift_part _ q,shift_part _ q,p.mem_ker (by omega)]
  rfl

theorem Resolved.shifted (h : Good b N) {cs : List (ℕ × ℕ)} (a : Resolved N cs D)
    (s : ℕ) : Resolved N (cs.map fun c => (c.1+s,c.2+s)) (D.shift s) := by
  induction cs generalizing U with
  | nil => trivial
  | cons c cs ih =>
    rw [Resolved] at a
    rw [List.map_cons,Resolved]
    obtain ⟨l,hl,p,hp,gp⟩ := a
    refine ⟨up l s,?_,shiftMap p s,shift_onto hp s,?_⟩
    · intro g hg
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hg
      exact ⟨Nat.add_le_add_right (hl k hk).1 _,Nat.add_le_add_right (hl k hk).2 _⟩
    let j : Map (p.ker.shift s) (shiftMap p s).ker N := {
      lin _ := LinearMap.id
      send := fun {t x} e hx => (shift_kernel p s e x).mpr hx
      sq := fun {t a x} _ _ => (sq_up l s t a x).symm }
    exact transport h (ih gp) j
      (fun {_} e x hx => ⟨x,(shift_kernel p s e x).mp hx,rfl⟩) (fun _ _ z => z)

end Barratt.Steen

end
