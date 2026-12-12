import Barratt.Sym.Law

/-! Extension of arbitrary reduced cochains and preservation of inclusions
by the reduced suspension. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

def Monic (f : Map S T) := ∀ ⦃X : Type⦄, Function.Injective (@f.app X)

namespace Monic
variable {f : Map S T} (h : Monic f)

def retract (f : Map S T) (x : T.el X) : S.el X :=
  letI : Nonempty (S.el X) := ⟨S.pt⟩
  Function.invFun (@f.app X) x

include h in
theorem retract_app (x : S.el X) : retract f (f.app x) = x :=
  letI : Nonempty (S.el X) := ⟨S.pt⟩
  Function.leftInverse_invFun (@h X) x

include h in
theorem retract_pt : retract f (T.pt (X := X)) = S.pt := by
  simpa only [Map.base] using retract_app h (S.pt (X := X))

include h in
theorem extend {u : Op S} (du : Degree n u) (ru : Reduced u) :
    ∃ v, Degree n v ∧ Reduced v ∧ rest f v = u := by
  let v : Op T := fun i x => u i (retract f x)
  refine ⟨v,?_,?_,?_⟩
  · apply Grade.deg (n := n+1) (i := 0) _ rfl
    intro i hi x
    exact du.grade rfl i hi _
  · intro X
    funext l
    change u l.length (retract f (T.res l.get T.pt)) = 0
    rw [Obj.res_pt,retract_pt h,← eval_all u _,ru]; rfl
  · funext i x
    exact congrArg (u i) (retract_app h x)

open Tent

def wall (S : Obj) := Cof.side (Map.zero S dot)

theorem wall_full (a : X → Prop) (x : S.el (Subtype a)) (e : ∀ i, a i) :
    (wall S).app (mk a x) = (sus S).pt := by
  have E : a = fun _ => True := funext (fun i => propext (iff_true_intro (e i)))
  subst a
  let j := fun i : X => (⟨i,trivial⟩ : Subtype fun _ : X => True)
  have p := congrArg (fun t => t.app (S.res j x)) (Cof.join (Map.zero S dot))
  change (sus S).pt = (wall S).app (mk _ (S.res Subtype.val (S.res j x))) at p
  rw [Obj.res_res,show j ∘ Subtype.val = id from rfl,Obj.res_id] at p
  exact p.symm

open Classical in
def reverseCone (h : Monic f) (X : Type) : (cone T).el X → (sus S).el X :=
  Quot.lift (fun y : Piece T X => if ∀ i, y.1 i then (sus S).pt
    else (wall S).app (mk y.1 (retract f y.2))) (by
      rintro ⟨a,x⟩ ⟨b,y⟩ ⟨hx,hy⟩
      change x = T.pt at hx
      change y = T.pt at hy
      simp only [hx,hy,retract_pt h,mk_root]
      change (if _ then _ else (wall S).app (cone S).pt) =
        (if _ then _ else (wall S).app (cone S).pt)
      simp)

def reverseSus (h : Monic f) (X : Type) : (sus T).el X → (sus S).el X :=
  Quot.lift (Sum.elim (fun _ => (sus S).pt) (reverseCone h X)) (by
    rintro _ _ ⟨x⟩
    change (sus S).pt = reverseCone h X ((inc T).app x)
    simp [reverseCone,inc,mk])

include h in
theorem sus_monic : Monic (Sus.map f) := by
  intro X
  apply Function.LeftInverse.injective (g := reverseSus h X)
  intro x
  induction x using Quot.inductionOn with
  | h x =>
    cases x with
    | inl t => rfl
    | inr z =>
      induction z using Quot.inductionOn with
      | h t =>
        rcases t with ⟨a,y⟩
        change reverseCone h X ((fmap f).app (mk a y)) = (wall S).app (mk a y)
        have ef : (fmap f).app (mk a y) = mk a (f.app y) := present a _
        rw [ef]
        classical
        change (if ∀ i, a i then (sus S).pt else
          (wall S).app (mk a (retract f (f.app y)))) = _
        rw [retract_app h]
        split
        · exact (wall_full _ _ (by assumption)).symm
        · rfl

end Monic

end Barratt.Sym

end

/-! Mapping extension into a high object. Iterating the pointed loop
construction decreases the degree threshold by one. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

def Short (S : Obj) (n : ℕ) :=
  ∀ ⦃j : ℕ⦄, n ≤ j → ∀ ⦃u : Op S⦄, Cycle j u → cls u = 0

def Flexible (S : Obj) (n : ℕ) :=
  ∀ ⦃A B : Obj⦄ (i : Map A B), Table.Clean A → Table.Clean B → Monic i →
    Short A n → Short B n → ∀ f : Map A S, ∃ g : Map B S, i.then g = f

theorem Short.sus (a : Short S n) (p : 0 < n) : Short (Sym.sus S) (n+1) := by
  intro j hj u h
  obtain ⟨i,rfl⟩ : ∃ i, j=i+1+1 := ⟨j-2,by omega⟩
  exact (Sus.exact_iff h).mpr (a (by omega) (Sus.lower_cycle h))

theorem Flexible.loop (a : Flexible S (n+1)) (p : 0 < n) : Flexible (L S) n := by
  intro A B i ca cb hi ha hb f
  obtain ⟨g,eg⟩ := a (Sus.map i) ca.sus cb.sus hi.sus_monic (ha.sus p) (hb.sus p)
    (Sus.assemble (f.then (loopIn S)))
  refine ⟨pin cb (Sus.adjunct g),?_⟩
  have t := congrArg Sus.adjunct eg
  rw [Sus.compose_map,Sus.adjunct_assemble] at t
  exact Map.ext (fun x => loopIn_injective _ _ (congrArg (fun z => z.app x) t))

theorem Flexible.iterated (a : Flexible S (n+k)) (p : 0 < n) : Flexible (loops S k) n := by
  induction k generalizing S with
  | zero => exact a
  | succ k ih => exact ih (a.loop (n := n+k) (by omega))

theorem Flexible.weaken (a : Flexible S n) (b : m ≤ n) : Flexible S m := by
  intro A B i ca cb hi ha hb f
  exact a i ca cb hi (fun ⦃_⦄ hj => ha (b.trans hj)) (fun ⦃_⦄ hj => hb (b.trans hj)) f

theorem flexible_K (e : n ≤ j+1) : Flexible (K (j+1)) n := by
  intro A B i _ _ hi ha _ f
  have c := (fund_cycle _).rest f
  obtain ⟨v,hv,rv,ev⟩ := primitive c.dim c.red (ha e c)
  obtain ⟨w,hw,rw',ew⟩ := hi.extend hv rv
  let g := classify (show Cycle (j+1) (diff w) from ⟨hw.diff,rw'.diff,diff_diff _⟩)
  refine ⟨g,classify_eq _ _ ?_⟩
  rw [← rest_rest]
  unfold g
  rw [classify_fund,rest_diff,ew,ev]

theorem Short.primitive_extension {i : Map S T} (hi : Monic i)
    (a : Short S n) (b : Short T n) (p : 0 < n) (l : n ≤ r)
    {x : Op T} (h : Cycle (r+1) x)
    {y : Op S} (hy : Degree r y) (ry : Reduced y) (e : diff y = rest i x) :
    ∃ z, Degree r z ∧ Reduced z ∧ diff z = x ∧ rest i z = y := by
  obtain ⟨j,rfl⟩ : ∃ j, r=j+1 := ⟨r-1,by omega⟩
  obtain ⟨u,hu,ru,eu⟩ := primitive h.dim h.red (b (by omega) h)
  have g : Cycle (j+1) (y+rest i u) := ⟨hy.add (hu.rest _),ry.add (ru.rest _),
    by rw [diff_add,← rest_diff,eu,e,cancel]⟩
  obtain ⟨v,hv,rv,ev⟩ := primitive g.dim g.red (a l g)
  obtain ⟨w,hw,rw',ew⟩ := hi.extend hv rv
  exact ⟨diff w + u,hw.diff.add hu,rw'.diff.add ru,by rw [diff_add,diff_diff,zero_add,eu],
    by rw [rest_add,rest_diff,ew,ev,add_assoc,cancel,add_zero]⟩

end Barratt.Sym

end

/-! A simplex with an isolated basepoint, included into the simplex
with one more vertex. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Sep

def obj (X : Type) : Obj where
  el Y := {f : Y → Option X // f = (fun _ => none) ∨ ∃ g : Y → X, f = some ∘ g}
  res t f := ⟨f.1 ∘ t,by
    rcases f.2 with h|⟨g,h⟩
    · exact Or.inl (by rw [h]; rfl)
    · exact Or.inr ⟨g ∘ t,by rw [h]; rfl⟩⟩
  pt := ⟨fun _ => none,Or.inl rfl⟩
  res_pt _ := rfl
  res_id _ := rfl
  res_res _ _ _ := rfl

def incl (X : Type) : Map (obj X) (delta (none : Option X)) :=
  ⟨fun f => f.1,rfl,fun _ _ => rfl⟩

theorem mono (X : Type) : Monic (incl X) := fun ⦃_⦄ => Subtype.val_injective

theorem clean (X : Type) : Table.Clean (obj X) := fun _ =>
  Subtype.ext (funext fun i => Fin.elim0 i)

def full (f : Y → X) : (obj X).el Y := ⟨some ∘ f,Or.inr ⟨f,rfl⟩⟩

theorem cases' (f : (obj X).el Y) : f = (obj X).pt ∨ ∃ g, f = full g := by
  rcases f.2 with h|⟨g,h⟩
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr ⟨_,Subtype.ext h⟩

theorem full_inj {f g : Y → X} (h : full f = full g) : f = g := by
  have t := congrArg (fun z : (obj X).el Y => z.1) h
  exact funext fun i => Option.some.inj (congrFun t i)

theorem isolated {f : Y → X} (h : (obj X).pt = full f) : IsEmpty Y := by
  have t := congrArg (fun z : (obj X).el Y => z.1) h
  exact ⟨fun i => (show (none : Option X) ≠ some (f i) by simp) (congrFun t i)⟩

open Classical in
def send (x : S.el X) (y : (obj X).el Y) : S.el Y :=
  if h : ∃ f, y = full f then S.res h.choose x else S.pt

theorem send_pt (c : Table.Clean S) (x : S.el X) :
    send x ((obj X).pt (X := Y)) = S.pt := by
  rw [send]
  split
  · rename_i h
    have := isolated h.choose_spec
    exact c.empty _
  · rfl

theorem send_full (x : S.el X) (f : Y → X) : send x (full f) = S.res f x := by
  have t : ∃ g, full f = full g := ⟨_,rfl⟩
  rw [send,dif_pos t,← full_inj t.choose_spec]

def assign (c : Table.Clean S) (x : S.el X) : Map (obj X) S where
  app := send x
  base := send_pt c x
  natural t f := by
    rcases cases' f with rfl|⟨g,rfl⟩
    · rw [Obj.res_pt,send_pt c,send_pt c,Obj.res_pt]
    · change send x (full (g ∘ t)) = _
      rw [send_full,send_full,Obj.res_res]

def body (a : X) : Raw (delta a) (obj X) := ⟨full,fun _ _ => rfl⟩

open Classical in
def put (a : X) (v : Op (delta a)) : Op (obj X) :=
  fun i x => if h : ∃ f, x = full f then v i h.choose else 0

theorem put_pre (a : X) (v : Op (delta a)) : (body a).pre (put a v) = v := by
  funext i x
  have h : ∃ f, full x = full f := ⟨_,rfl⟩
  change put a v i (full x) = _
  rw [put,dif_pos h,← full_inj h.choose_spec]

theorem put_red (a : X) {v : Op (delta a)} (h : Degree n v) : Reduced (put a v) := by
  intro Y
  funext l
  simp only [eval,Obj.res_pt,put,Pi.zero_apply]
  split
  · rename_i t
    have ht := isolated t.choose_spec
    have el : l.length = 0 := by
      by_contra e
      exact ht.false ⟨0,by omega⟩
    exact h.grade (i := 0) rfl _ (Or.inl el) _
  · rfl

end Sep

end Barratt.Sym

end
