import Barratt.Sym.Global

/-! Cohomology equivalence for unpointed maps. The cochain
homotopy uses the prism on the simplex vertices. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T P U : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {u v w : Row L S} {x y : Op S}

variable {f g : Raw S T}

structure Iso (f : Raw S T) : Prop where
  detect : ∀ {n : ℕ} {u : Op T}, ClosedAt n u → Vanish n (f.pre u) → Vanish n u
  lift : ∀ {n : ℕ} {u : Op S}, ClosedAt n u →
    ∃ v, ClosedAt n v ∧ Vanish n (u + f.pre v)

def Connect (f g : Raw S T) := ∃ h : Slide S T, h.face true = f ∧ h.face false = g

theorem Connect.boundary (a : Connect f g) {v : Op T} (h : ClosedAt n v) :
    Vanish n (f.pre v + g.pre v) := by
  obtain ⟨p,rfl,rfl⟩ := a
  cases n with
  | zero =>
    rw [h.1.to_zero le_rfl,Raw.pre_zero,Raw.pre_zero,zero_add]
    exact Vanish.zero _ _
  | succ n => exact ⟨_,h.1.run p,p.closed v h.2⟩

theorem Iso.of_inverse (r : Raw T S)
    (a : Connect (ident S).raw (f.then r)) (b : Connect (ident T).raw (r.then f)) :
    Iso f where
  detect h e := by
    have q := b.boundary h
    rw [Raw.pre_id,add_comm] at q
    exact (e.pre r).plus q
  lift {n u} h := ⟨r.pre u,h.pre r,a.boundary h⟩

theorem Iso.id (S : Obj) : Iso (ident S).raw :=
  ⟨fun _ h => h,fun {_ u} h => ⟨u,h,by rw [Raw.pre_id,cancel]; exact Vanish.zero _ _⟩⟩

theorem Iso.comp {r : Raw T U} (a : Iso f) (b : Iso r) : Iso (f.then r) where
  detect h e := b.detect h (a.detect (h.pre r) e)
  lift h := by
    obtain ⟨v,hv,ev⟩ := a.lift h
    obtain ⟨w,hw,ew⟩ := b.lift hv
    refine ⟨w,hw,?_⟩
    have e := ev.add (ew.pre f)
    rwa [Raw.pre_add,← add_assoc,add_assoc _ (f.pre v) (f.pre v),cancel,add_zero] at e

theorem Iso.cancel_right {r : Raw T U} (a : Iso (f.then r)) (b : Iso r) : Iso f where
  detect h e := by
    obtain ⟨v,hv,ev⟩ := b.lift h
    have z := e.plus (ev.pre f)
    have t := (a.detect hv z).pre r
    rw [add_comm] at ev
    exact t.plus ev
  lift h := by
    obtain ⟨v,hv,ev⟩ := a.lift h
    exact ⟨r.pre v,hv.pre r,ev⟩

def center (a : X) : Raw (delta a) (delta ()) := ⟨fun _ _ => (),fun _ _ => rfl⟩
def atPoint (a : X) : Raw (delta ()) (delta a) := ⟨fun _ _ => a,fun _ _ => rfl⟩
theorem center_iso (a : X) : Iso (center a) :=
  Iso.of_inverse (atPoint a) ⟨simplexSlide a,rfl,rfl⟩
    ⟨simplexSlide (),rfl,rfl⟩

theorem delta_iso {a : X} {b : Y} (s : Raw (delta a) (delta b)) : Iso s := by
  apply Iso.cancel_right (r := center b) _ (center_iso _)
  exact center_iso a

end Barratt.Sym

end

/-! A graded lifting condition for a map of differential rows. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T P U : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {u v w : Row L S} {x y : Op S}

namespace DG
variable {M : DG L S} {N : DG L T} {a : Raw S T}

structure Transfer (M : DG L S) (N : DG L T) (a : Raw S T) : Prop where
  pre : ∀ u, rpre a (N.D u) = M.D (rpre a u)
  solve : ∀ {n : ℕ} {u : Row L T} {z : Row L S},
    N.Z (n+1) u → Sized n z → M.D z = rpre a u →
    ∃ v, Sized n v ∧ N.D v = u ∧ M.Bd n (z + rpre a v)

theorem Transfer.detect (t : Transfer M N a) {v : Row L T}
    (h : N.Z n v) (e : M.Bd n (rpre a v)) : N.Bd n v := by
  cases n with
  | zero => rw [h.1.vanish]; exact Bd.zero _ _
  | succ n =>
    obtain ⟨z,hz,ez⟩ := e
    obtain ⟨v,hv,ev,_⟩ := t.solve h hz ez
    exact ⟨v,hv,ev⟩

theorem Transfer.lift (t : Transfer M N a) (h : M.Z n u) :
    ∃ v, N.Z n v ∧ M.Bd n (u + rpre a v) := by
  obtain ⟨v,hv,ev,g⟩ := t.solve (Z.zero _ _) h.1 h.2
  exact ⟨v,⟨hv,ev⟩,g⟩

theorem Transfer.on_cycle (t : Transfer M N a) {v : Row L T} (h : N.Z n v) :
    M.Z n (rpre a v) := ⟨h.1.rpre a,by rw [← t.pre,h.2,rpre_zero]⟩

theorem Transfer.on_bd (t : Transfer M N a) {v : Row L T} (h : N.Bd n v) :
    M.Bd n (rpre a v) := by
  obtain ⟨v,hv,rfl⟩ := h
  exact ⟨_,hv.rpre a,(t.pre v).symm⟩

theorem Transfer.action (t : Transfer M N a) (x : Op T) (v : Row L T) :
    rpre a (N.action x v) = M.action (a.pre x) (rpre a v) := by
  simp only [DG.action,rpre_add,t.pre,rpre_ht,rpre_rt]

theorem plain_transfer (h : Iso a) : Transfer (plain S) (plain T) a := by
  refine ⟨fun _ => funext fun _ => a.pre_diff _,?_⟩
  intro n v z hv hz e
  have g : ClosedAt (n+1) (v ()) := ⟨hv.1 (),congrFun hv.2 ()⟩
  obtain ⟨w,hw,ew⟩ := h.detect g ⟨_,hz (),congrFun e ()⟩
  have u : ClosedAt n (z () + a.pre w) :=
    ⟨(hz ()).add (hw.pre a),by
      rw [diff_add,← Raw.pre_diff,ew,rev_sum]; exact congrFun e ()⟩
  obtain ⟨q,hq,r,hr,er⟩ := h.lift u
  refine ⟨fun _ => w+q,fun _ => hw.add hq.1,?_,fun _ => r,fun _ => hr,?_⟩
  · funext i; cases i
    change diff (w+q) = v ()
    rw [diff_add,ew,hq.2,add_zero]
  · funext i; cases i
    change diff r = z () + a.pre (w+q)
    rw [er,Raw.pre_add,add_assoc]

end DG

end Barratt.Sym

end

/-! The lifting condition persists after adjoining a generator.
First solve the upper block, then the corrected lower block. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T P U : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {u v w : Row L S} {x y : Op S}

namespace DG
variable {M : DG L S} {N : DG L T} {a : Raw S T}

theorem action_shift (M : DG L S) (A : Datum S d) (h : Sized (n-d) u) :
    Sized (n+1) (M.action A.x u) := by
  by_cases e : d ≤ n
  · have g := M.action_fits h A.dim
    rwa [Nat.sub_add_cancel e] at g
  · rw [show u = 0 from Sized.vanish (by rwa [Nat.sub_eq_zero_of_le (by omega : n ≤ d)] at h),
      M.action_zero]
    exact Sized.zero _ _ _

theorem action_back (M : DG L S) (A : Datum S d) (h : Sized (n-d-1) u) :
    Sized n (M.action A.x u) := by
  cases n with
  | zero =>
    rw [Nat.zero_sub,Nat.zero_sub] at h
    rw [h.vanish,M.action_zero]; exact Sized.zero _ _ _
  | succ n => rw [show n+1-d-1 = n-d by omega] at h; exact M.action_shift A h

theorem Transfer.more (t : Transfer M N a) (A : Datum T d) :
    Transfer (M.more (A.pre a)) (N.more A) a := by
  have act (w : Row L T) : rpre a (N.action A.x w) =
      M.action (A.pre a).x (rpre a w) := t.action _ _
  refine ⟨?_,?_⟩
  · intro z
    apply join_ext <;>
      simp only [more_D,lo_pre,hi_pre,lo_join,hi_join,rpre_add,t.pre,act]
  intro n u z h g e
  have h₁ : N.D (hi u) = 0 := congrArg hi h.2
  have h₂ : N.D (lo u) = N.action A.x (hi u) := row_rev.mp (congrArg lo h.2)
  have e₁ : M.D (hi z) = rpre a (hi u) := congrArg hi e
  have e₂ : M.D (lo z) + M.action (A.pre a).x (hi z) = rpre a (lo u) := congrArg lo e
  have sh : Sized (n-d+1) (hi u) := by
    rcases h.1.hi_cases with q|⟨j,hj,hj'⟩
    · rw [q]; exact Sized.zero _ _ _
    by_cases q : j = 0
    · subst j; rw [hj'.vanish]; exact Sized.zero _ _ _
    rwa [show n-d+1=j by omega]
  obtain ⟨v,hv,ev,w,hw,ew⟩ := t.solve ⟨sh,h₁⟩ g.hi e₁
  have g₁ : N.Z (n+1) (lo u + N.action A.x v) :=
    ⟨h.1.lo.add (N.action_shift A hv),by
      rw [N.add,N.action_chain hv A.dim A.closed,ev,h₂,row_cancel]⟩
  have g₂ : M.D (lo z + M.action (A.pre a).x w) = rpre a (lo u + N.action A.x v) := by
    rw [M.add,M.action_chain hw (A.pre a).dim (A.pre a).closed,ew,action_add,
      ← add_assoc,e₂,rpre_add,act]
  obtain ⟨b,hb,eb,c,hc,ec⟩ := t.solve g₁ (g.lo.add (M.action_back _ hw)) g₂
  refine ⟨join d b v,hb.join hv,?_,join d c w,hc.join ?_,?_⟩
  · simp only [more_D,lo_join,hi_join,eb,ev,add_assoc,row_cancel,add_zero,join_pair]
  · rwa [show n-1-d=n-d-1 by omega]
  · apply join_ext
    · simp only [more_D,lo_join,hi_join,lo_add,lo_pre,ec]
      rw [add_right_comm,add_assoc (lo z),row_cancel,add_zero]
    · simp only [more_D,hi_join,hi_add,hi_pre,ew]

end DG

end Barratt.Sym

end

/-! The comparison test is invariant under a cohomology
equivalence both downstairs and upstairs. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U B E P : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {p : Cover E B} {f : Raw S B} {g : Raw T B} {r : Raw U B}

namespace Seq
open Link

variable (l : Seq p)

theorem transfer (a : Over f g) (h : Iso a.map) :
    DG.Transfer (tower f l) (tower g l) a.map := by
  induction l with
  | nil => exact DG.plain_transfer h
  | cons c l ih =>
    have e : (c.datum.pre g).pre a.map = c.datum.pre f := by
      change Datum.pre c.datum (a.map.then g) = _
      rw [a.eq]
    have t := ih.more (c.datum.pre g)
    rw [e] at t
    exact t

theorem lift_iff (a : Over f g) (h : Iso a.map) (q : Iso (a.up p)) :
    (see f l).Lift n ↔ (see g l).Lift n := by
  have t := transfer l a h
  constructor
  · intro hg x hx
    obtain ⟨v,hv,ev⟩ := hg (hx.pre (a.up p))
    obtain ⟨w,hw,ew⟩ := t.lift hv
    refine ⟨w,hw,q.detect (hx.add ((see g l).on_Z hw)) ?_⟩
    have e := ev.add ((see f l).on_Bd ew)
    rw [Link.add,← add_assoc,add_assoc _ ((see f l).J v) ((see f l).J v),cancel,add_zero] at e
    rw [Raw.pre_add,pre_j]; exact e
  · intro hg x hx
    obtain ⟨v,hv,ev⟩ := q.lift hx
    obtain ⟨w,hw,ew⟩ := hg hv
    refine ⟨_,t.on_cycle hw,?_⟩
    have e := ev.add (ew.pre (a.up p))
    rw [Raw.pre_add,pre_j,← add_assoc,add_assoc _ ((a.up p).pre v) ((a.up p).pre v),
      cancel,add_zero] at e
    exact e

theorem detect_iff (a : Over f g) (h : Iso a.map) (q : Iso (a.up p)) :
    (see f l).Detect n ↔ (see g l).Detect n := by
  have t := transfer l a h
  constructor
  · intro hg x hx e
    exact t.detect hx (hg (t.on_cycle hx) (by rw [← pre_j]; exact e.pre _))
  · intro hg x hx e
    obtain ⟨w,hw,ew⟩ := t.lift hx
    have z := (see f l).on_Bd ew
    rw [Link.add,← pre_j] at z
    have r := hg hw (q.detect ((see g l).on_Z hw) (e.plus z))
    rw [add_comm] at ew
    exact (t.on_bd r).plus ew

theorem bound_iff (a : Over f g) (h : Iso a.map) (q : Iso (a.up p)) :
    (see f l).Bound n ↔ (see g l).Bound n :=
  ⟨fun z => comparison ((lift_iff l a h q).mp z.lift) ((detect_iff l a h q).mp z.detect),
    fun z => comparison ((lift_iff l a h q).mpr z.lift) ((detect_iff l a h q).mpr z.detect)⟩

end Seq

end Barratt.Sym

end

/-! The cover by primitives of an ordinary cocycle. It splits
over each simplex by a choice of one vertex. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U B E P : Obj} {X Y : Type} {L : Shape} {k n m : ℕ}
variable {p : Cover E B} {f : Raw S B} {g : Raw T B} {r : Raw U B}

def cobCover (n : ℕ) : Cover (forms n) (K (n+1)) where
  map := (cob n).raw
  onto x := by
    refine ⟨⟨front () x.1,x.2.1.front _⟩,Subtype.ext ?_⟩
    have e := front_d x.1 ()
    rw [x.2.2,show front () (0 : Co Unit F₂) = 0 from rfl,eq_comm,sub_eq_zero] at e
    exact e.symm

def encode {u : Op S} (h : Degree n u) (g : diff u = 0) : Raw S (K n) where
  app x := ⟨eval u x,h x,by rw [← eval_diff,g,eval_zero]⟩
  natural _ _ := Subtype.ext (eval_res _ _ _)

theorem encode_fund {u : Op S} (h : Degree n u) (g : diff u = 0) :
    (encode h g).pre (fund n) = u := by
  apply op_ext; intro X x; rw [Raw.eval_pre,eval_fund]; rfl

theorem raw_ext_K {f g : Raw S (K n)} (h : f.pre (fund n) = g.pre (fund n)) :
    f = g := by
  apply Raw.ext
  intro X x
  have e := congrArg (fun z => eval z x) h
  rw [Raw.eval_pre,Raw.eval_pre,eval_fund,eval_fund] at e
  exact Subtype.ext e

structure Sec (f : Raw S (K (n+1))) where
  u : Op S
  dim : Degree n u
  eq : diff u = f.pre (fund (n+1))

namespace Sec
variable {f : Raw S (K (n+1))} {g : Raw T (K (n+1))}

theorem simplex {a : X} (f : Raw (delta a) (K (n+1))) : Nonempty (Sec f) := by
  have h := (fund_cycle (n+1)).dim.pre f
  have e : diff (f.pre (fund (n+1))) = 0 := by
    rw [← Raw.pre_diff,(fund_cycle _).closed,Raw.pre_zero]
  let v := f.pre (fund (n+1))
  have g := diff_insert v
  change diff v = 0 at e
  rw [e,insert_zero,add_zero] at g
  exact ⟨⟨rest (put a) (insert v),h.insert.rest _,by rw [← rest_diff,g]; rfl⟩⟩

def pre (t : Sec g) (a : Over f g) : Sec f :=
  ⟨a.map.pre t.u,t.dim.pre a.map,by rw [← Raw.pre_diff,t.eq,Raw.pre_pre,a.eq]⟩

theorem eq_at (t : Sec f) (z : S.el X) : d (eval t.u z) = (f.app z).1 := by
  rw [← eval_diff,t.eq,Raw.eval_pre,eval_fund]

def rem (t : Sec f) : Raw ((cobCover n).pullback f) (K n) where
  app z := ⟨z.1.2.1 + eval t.u z.1.1,z.1.2.2.add (t.dim _),by
    have he : (f.app z.1.1).1 = d z.1.2.1 := congrArg (fun v : Label _ (n+1) => v.1) z.2
    rw [d_add,t.eq_at,he,twice_zero]⟩
  natural k z := Subtype.ext (by
    change pull k z.1.2.1 + eval t.u (S.res k z.1.1) = pull k (z.1.2.1 + eval t.u z.1.1)
    rw [eval_res,pull_add])

def recover (t : Sec f) (x : S.el X) (v : (K n).el X) :
    ((cobCover n).pullback f).el X :=
  ⟨(x,⟨v.1 + eval t.u x,v.2.1.add (t.dim _)⟩),Subtype.ext (by
    change (f.app x).1 = d (v.1+eval t.u x)
    rw [d_add,v.2.2,zero_add,t.eq_at])⟩

theorem rem_recover (t : Sec f) (x : S.el X) (v : (K n).el X) :
    t.rem.app (t.recover x v) = v := Subtype.ext (by
      change v.1 + eval t.u x + eval t.u x = v.1
      rw [add_assoc,twice_zero,add_zero])

theorem recover_rem (t : Sec f) (z : ((cobCover n).pullback f).el X) :
    t.recover z.1.1 (t.rem.app z) = z := Subtype.ext (Prod.ext rfl (Subtype.ext (by
      change z.1.2.1 + eval t.u z.1.1 + eval t.u z.1.1 = z.1.2.1
      rw [add_assoc,twice_zero,add_zero])))

theorem recover_natural (t : Sec f) (k : X → Y) (x : S.el Y) (v : (K n).el Y) :
    ((cobCover n).pullback f).res k (t.recover x v) =
      t.recover (S.res k x) ((K n).res k v) := by
  refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
  change pull k (v.1 + eval t.u x) = pull k v.1 + eval t.u (S.res k x)
  rw [eval_res,pull_add]

end Sec

end Barratt.Sym

end

/-! Any change of simplex of the base gives a cohomology
equivalence on the total space of the cover by primitives. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U B E P : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {p : Cover E B} {f : Raw S B} {g : Raw T B} {r : Raw U B}

namespace Sec
variable {a : X} {b : Y} {f : Raw (delta a) (K (n+1))} {g : Raw (delta b) (K (n+1))}

def fixAt (t : Sec f) : Raw (K n) ((cobCover n).pullback f) where
  app v := t.recover (delta a).pt v
  natural k v := by rw [t.recover_natural,Obj.res_pt]

theorem rem_fix (t : Sec f) : t.fixAt.then t.rem = (ident (K n)).raw :=
  Raw.ext (fun v => t.rem_recover _ v)

def slide (t : Sec f) : Slide ((cobCover n).pullback f) ((cobCover n).pullback f) where
  act z := t.recover ((simplexSlide a).act z.1.1) ((K n).res Prod.snd (t.rem.app z))
  natural k z := by
    rw [t.recover_natural,Raw.natural,(K n).res_res,(K n).res_res]
    rfl

theorem contraction (t : Sec f) :
    Connect (ident ((cobCover n).pullback f)).raw (t.rem.then t.fixAt) := by
  refine ⟨t.slide,Raw.ext ?_,Raw.ext ?_⟩
  · intro Z z
    change ((cobCover n).pullback f).res (edge true)
        (t.recover ((simplexSlide a).act z.1.1) ((K n).res Prod.snd (t.rem.app z))) = z
    rw [t.recover_natural,(K n).res_res,show Prod.snd ∘ (@edge Z true) = id by rfl,Obj.res_id]
    exact t.recover_rem z
  · intro Z z
    change ((cobCover n).pullback f).res (edge false)
        (t.recover ((simplexSlide a).act z.1.1) ((K n).res Prod.snd (t.rem.app z))) = _
    rw [t.recover_natural,(K n).res_res,show Prod.snd ∘ (@edge Z false) = id by rfl,Obj.res_id]
    rfl

theorem rem_iso (t : Sec f) : Iso t.rem where
  detect h e := by
    have g := e.pre t.fixAt
    rwa [Raw.pre_pre,t.rem_fix,Raw.pre_id] at g
  lift {m u} h := ⟨_,h.pre t.fixAt,t.contraction.boundary h⟩

theorem fix_iso (t : Sec f) : Iso t.fixAt :=
  Iso.cancel_right (r := t.rem) (by rw [t.rem_fix]; exact Iso.id _) t.rem_iso

theorem up_iso (q : Over f g) : Iso (q.up (cobCover n)) := by
  obtain ⟨s⟩ := simplex g
  apply Iso.cancel_right (r := s.rem) _ s.rem_iso
  have e : (q.up (cobCover n)).then s.rem = (s.pre q).rem := by
    apply Raw.ext
    intro Z z
    apply Subtype.ext
    change z.1.2.1 + eval s.u (q.map.app z.1.1) = z.1.2.1 + eval (q.map.pre s.u) z.1.1
    rw [Raw.eval_pre]
  rw [e]
  exact (s.pre q).rem_iso

theorem test (q : Over f g) (l : Seq (cobCover n)) :
    (Seq.see f l).Bound k ↔ (Seq.see g l).Bound k :=
  Seq.bound_iff l q (delta_iso _) (up_iso q)

end Sec

end Barratt.Sym

end
