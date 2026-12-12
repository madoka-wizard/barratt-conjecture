import Barratt.Sym.Primary

/-! A primitive of a difference gives a simplicial homotopy
of the classifying maps. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U B E P : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {p : Cover E B} {f : Raw S B} {g : Raw T B} {r : Raw U B}

variable {u v : Op S}

def times (S : Obj) : Obj where
  el X := (X → Bool) × S.el X
  res k x := (x.1 ∘ k,S.res k x.2)
  pt := (fun _ => false,S.pt)
  res_pt _ := Prod.ext rfl (S.res_pt _)
  res_id _ := Prod.ext rfl (S.res_id _)
  res_res f g x := Prod.ext rfl (S.res_res f g x.2)

def side (S : Obj) (b : Bool) : Raw S (times S) := ⟨fun x => (fun _ => b,x),fun _ _ => rfl⟩
def dropTime (S : Obj) : Raw (times S) S := ⟨fun z => z.2,fun _ _ => rfl⟩

def slab (f : Raw (times S) T) : Slide S T where
  act x := f.app (Prod.fst,S.res Prod.snd x)
  natural k x := by
    rw [← f.natural]
    apply congrArg (fun z => f.app z)
    refine Prod.ext rfl ?_
    change S.res Prod.snd (S.res k x) = S.res (sides k) (S.res Prod.snd x)
    rw [S.res_res,S.res_res]; rfl

theorem slab_face (f : Raw (times S) T) (b : Bool) :
    (slab f).face b = (side S b).then f := by
  apply Raw.ext
  intro X x
  change T.res (edge b) (f.app (Prod.fst,S.res Prod.snd x)) = f.app (fun _ => b,x)
  rw [← f.natural]
  apply congrArg (fun z => f.app z)
  refine Prod.ext rfl ?_
  change S.res (edge b) (S.res Prod.snd x) = x
  rw [S.res_res]; exact S.res_id _

def color (u : Op S) : Op (times S) :=
  fun i z => if ∀ a, z.1 a = true then u i z.2 else 0

theorem color_dim (h : Degree n u) : Degree n (color u) := by
  intro X x l hl
  change (if ∀ a, x.1 (l.get a) = true then eval u x.2 l else 0) = 0
  split
  · exact h x.2 _ hl
  · rfl

@[simp] theorem color_true (u : Op S) : (side S true).pre (color u) = u := by
  funext i x; simp [Raw.pre,side,color]
theorem color_false (h : Degree n u) : (side S false).pre (color u) = 0 := by
  funext i x
  cases i with
  | zero =>
    change (if ∀ _ : Fin 0, false = true then u 0 x else 0) = 0
    rw [h.grade (i := 0) rfl 0 (Or.inl rfl) x]
    split <;> rfl
  | succ i => simp [Raw.pre,side,color]

theorem connect_K {f g : Raw S (K (n+1))}
    (e : cls (f.pre (fund (n+1))) = cls (g.pre (fund (n+1)))) : Connect f g := by
  obtain ⟨w,hw⟩ := eq_cls.mp e
  let v := g.pre (fund (n+1))
  let u := f.pre (fund (n+1))
  have h := (fund_cycle (n+1)).dim
  have t : Degree (n+1) (u+v) := (h.pre f).add (h.pre g)
  let a := piece (n+1) w
  have ea : diff a = u+v := by unfold a; rw [diff_piece,hw]; exact t.piece
  have ha : Degree n a := piece_degree n w
  let z := (dropTime S).pre v + diff (color a)
  have hz : Degree (n+1) z := ((h.pre g).pre _).add (color_dim ha).diff
  have ez : diff z = 0 := by
    simp only [z,diff_add,diff_diff,v,← Raw.pre_diff,(fund_cycle _).closed,Raw.pre_zero,add_zero]
  let q := encode hz ez
  refine ⟨slab q,?_,?_⟩
  · rw [slab_face]
    apply raw_ext_K
    rw [← Raw.pre_pre,encode_fund,show z = _ + _ from rfl,Raw.pre_add,Raw.pre_diff,color_true,ea]
    change v + (u+v) = u
    rw [add_comm u,← add_assoc,cancel,zero_add]
  · rw [slab_face]
    apply raw_ext_K
    rw [← Raw.pre_pre,encode_fund,show z = _ + _ from rfl,Raw.pre_add,Raw.pre_diff,
      color_false ha,diff_zero,add_zero]
    rfl

theorem Connect.cls {f g : Raw S T} (h : Connect f g)
    {w : Op T} (q : Cycle n w) : Sym.cls (f.pre w) = Sym.cls (g.pre w) := by
  have e := (h.boundary (v := w) (n := n+1) ⟨q.dim.grade rfl,q.closed⟩).cls_zero
  rwa [map_add,rev_add] at e

end Barratt.Sym

end

/-! Primary squares on classes and invariance under replacement
of the representing cocycle. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U B E P : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {p : Cover E B} {f : Raw S B} {g : Raw T B} {r : Raw U B}

variable {u v : Op S}

theorem Cycle.congr_op (h : Cycle (n+1) u) (g : Cycle (n+1) v) (e : cls u = cls v)
    {w : Op (K (n+1))} (q : Cycle k w) :
    cls (Sym.rest (classify h) w) = cls (Sym.rest (classify g) w) := by
  apply Connect.cls (f := (classify h).raw) (g := (classify g).raw) _ q
  exact connect_K (by change cls (Sym.rest (classify h) (fund _)) = cls (Sym.rest (classify g) (fund _)); rw [classify_fund,classify_fund,e])

theorem Cycle.congr_sq (h : Cycle n u) (g : Cycle n v) (e : cls u = cls v) (k : ℕ) :
    cls (Sym.square n k u) = cls (Sym.square n k v) := by
  cases n with
  | zero =>
    have z (x : Op S) (hx : Degree 0 x) : Sym.square 0 k x = if k = 0 then x else 0 := by
      by_cases f : k = 0
      · subst k
        apply op_ext
        intro X a
        rw [eval_square,sq_zero (hx a),if_pos rfl]
      apply op_ext
      intro X a
      rw [eval_square,sq_unstable (by omega),if_neg f,eval_zero]
    rw [z u h.dim,z v g.dim]; split <;> first | exact e | rfl
  | succ n =>
    have r := h.congr_op g e ((fund_cycle (n+1)).square k)
    rwa [rest_square,rest_square,classify_fund,classify_fund] at r

theorem Cycle.cls_add_sq (h : Cycle n u) (g : Cycle n v) (k : ℕ) :
    cls (Sym.square n k (u+v)) = cls (Sym.square n k u) + cls (Sym.square n k v) := by
  rw [← map_add]
  by_cases e : k ≤ n
  · rw [square_eq e,square_eq e,square_eq e]
    apply eq_cls.mpr
    refine ⟨mult (n-k+1) u v,?_⟩
    rw [diff_mult_succ,h.closed,g.closed,mult_zero,zero_mult,add_zero,add_zero,
      mult_add,mult_right_add,mult_right_add]
    funext j z
    simp only [Pi.add_apply]; grind
  have t (w : Op S) : Sym.square n k w = 0 := by
    apply op_ext; intro X x; rw [eval_square,sq_unstable (by omega),eval_zero]
  rw [t,t,t,zero_add]

theorem Cycle.identity_sq (h : Cycle n u) : Sym.square n 0 u = u := by
  apply op_ext
  intro X x
  rw [eval_square,sq_zero (h.dim x)]

end Barratt.Sym

end
