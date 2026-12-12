import Barratt.Steenrod.Hom

/-! Interpretation of generator boundaries and verification that the
composite vanishes on the whole free module. -/
noncomputable section
namespace Barratt.Steen
open AS

namespace Free
open Space
variable {l f r : Frame} {g : ℕ × ℕ} {u z : Pack}
variable {b : Book} {t d n m a i j k v w N : ℕ}

def assigned (b : Book) (l f : Frame) (i : ℕ) :=
  let g := f[i]?.getD (0,0)
  emit b g.1 l g.2

theorem assigned_at (b : Book) (l : Frame) (p : f[i]? = some g) :
    assigned b l f i = emit b g.1 l g.2 := by simp [assigned,p]

def Legal (b : Book) (N : ℕ) (l f : Frame) :=
  ∀ g ∈ f, g.1 ≤ N ∧ g.2 < 2 ^ size b g.1 l

theorem legal (e : m ≤ N) (p : f.all (goodFrame b l m) = true) : Legal b N l f := by
  intro g hg
  have t := List.all_eq_true.mp p g hg
  simp only [goodFrame,Bool.and_eq_true,decide_eq_true_eq] at t
  exact ⟨t.1.trans e,t.2⟩

theorem Legal.tail (p : Legal b N l (g::f)) : Legal b N l f :=
  fun x hx => p x (List.mem_cons_of_mem _ hx)

theorem Legal.fits (p : Legal b N l f) (h : Good b N) :
    Fits (system l) f (assigned b l f) := by
  intro i g e
  rw [assigned_at b l e]
  exact emit_part h (p g (List.mem_of_getElem? e)).1 _ _

def delta (h : Good b N) (p : Legal b N l f) : Map (system f) (system l) N :=
  lift h (p.fits h)

theorem emit_word (h : Good b N) (e : t ≤ N) (l : Frame) (g : ℕ × ℕ)
    (hv : v < 2 ^ width b t g.1) :
    emit b t l (applyBits 8 0 v (applyWord b l g.1 g.2 (t-g.1) (t-g.1))) =
      partEval (system l) b t g.1 (emit b g.1 l g.2) v := by
  by_cases q : g.1 ≤ t
  · rw [partEval,if_pos q,Action.read]
    rw [width,if_pos q] at hv
    have r : b.dim (t-g.1) ≤ 2^8 := (b.dim_lt _).le
    rw [binary_bits (emit_binary b t l) _ (hv.trans_le (Nat.pow_le_pow_right (by decide) r)),
      vec_pad _ hv r]
    apply vec_congr
    intro i hi
    rw [zero_add]
    have z := word_action h (show g.1+(t-g.1) ≤ N by omega) l g.2
      (h.loc (show t-g.1 ≤ N by omega) hi) le_rfl
    rwa [Nat.add_sub_of_le q] at z
  have z : v=0 := by simpa [width,q] using hv
  rw [z,applyBits,if_pos rfl,(emit_binary ..).1,(part_binary ..).1]

theorem emit_boundary (h : Good b N) (e : t ≤ N) (l f : Frame) (v : ℕ) :
    emit b t l (boundary b l t v f) = eval (system l) b t f (assigned b l f) v := by
  induction f generalizing v with
  | nil => rw [boundary,eval,(emit_binary ..).1]
  | cons g f ih =>
    rw [boundary,eval]
    simp only [(emit_binary b t l).2,ih,emit_word h e l g
      (Nat.mod_lt v (by positivity : 0 < 2 ^ width b t g.1))]
    rfl

theorem delta_eval (h : Good b N) (p : Legal b N l f) (e : t ≤ N)
    (hv : v < 2 ^ size b t f) :
    (delta h p).lin t (emit b t f v) = emit b t l (boundary b l t v f) := by
  rw [delta,lift_eval h (p.fits h) e hv,emit_boundary h e]

theorem chain_zero (h : Good b N) (p : Legal b N l f) (q : Legal b N f r)
    (c : r.all (chain b l f) = true) (e : t ≤ N) (hu : u ∈ (system r).part t) :
    (delta h p).lin t ((delta h q).lin t u) = 0 := by
  obtain ⟨v,hv,rfl⟩ := emit_surj h e hu
  rw [show delta h q = lift h (q.fits h) from rfl,lift_eval h (q.fits h) e hv]
  have z : ∀ i g, r[i]? = some g → g.1 ≤ t →
      (delta h p).lin g.1 (assigned b f r i) = (0 : ℕ → Pack) i := by
    intro i g hg _
    have mem := List.mem_of_getElem? hg
    have a := q g mem
    have y : boundary b l g.1 g.2 f = 0 := beq_iff_eq.mp (List.all_eq_true.mp c g mem)
    rw [assigned_at b f hg,delta_eval h p a.1 a.2,y,(emit_binary ..).1]
    rfl
  rw [map_eval _ h e (q.fits h) z,eval_null]

end Free

end Barratt.Steen

end

/-! Generators belong to the stated degrees and have the prescribed
images. -/
noncomputable section
namespace Barratt.Steen
open AS

namespace Free
open Space
variable {U V W : Type} [AddCommGroup U] [Module F₂ U]
  [AddCommGroup V] [Module F₂ V] [AddCommGroup W] [Module F₂ W]
variable {D : Action U} {E : Action V} {F : Action W} {x y : U} {p q : ℕ → U}
variable {l f r : Frame} {g : ℕ × ℕ} {u z : Pack}
variable {b : Book} {t d n m a i j k v w N : ℕ}

def basis : ℕ → Pack
  | 0 => join (gen 64) 0
  | i+1 => join 0 (basis i)

theorem basis_data (h : Good b N) (hg : l[i]? = some g) (D : Action U) (p : ℕ → U) :
    ∃ v < 2 ^ size b g.1 l,
      emit b g.1 l v = basis i ∧ eval D b g.1 l p v = p i := by
  induction l generalizing i p with
  | nil => simp at hg
  | cons a l ih =>
    cases i with
    | zero =>
      simp at hg
      subst a
      have y : width b g.1 g.1 = 1 := by rw [width,if_pos le_rfl,Nat.sub_self,h.dim0]
      rw [size]
      have r : 1 < 2 ^ width b g.1 g.1 := by rw [y]; decide
      refine ⟨_,merge_lt r (show 0 < 2 ^ size b g.1 l by positivity),?_,?_⟩
      · rw [emit,low_merge r,high_merge r,(emit_binary ..).1,block,if_pos le_rfl,
          Nat.sub_self,basis]
        have e := code_single h (Nat.zero_le _) Place.start 64
        exact congrArg (fun z => join z 0) e
      · rw [eval,low_merge r,high_merge r,(eval_binary ..).1,add_zero,partEval,
          if_pos le_rfl,Nat.sub_self]
        exact D.single h (Nat.zero_le _) Place.start _ _
    | succ i =>
      obtain ⟨v,hv,ev,fv⟩ := ih (i := i) hg (next p)
      rw [size]
      have r : 0 < 2 ^ width b g.1 a.1 := by positivity
      refine ⟨_,merge_lt r hv,?_,?_⟩
      · rw [emit,low_merge r,high_merge r,(block_binary ..).1,ev,basis]
      · rw [eval,low_merge r,high_merge r,(part_binary ..).1,zero_add,fv]; rfl

theorem basis_mem (h : Good b N) (hg : l[i]? = some g) (e : g.1 ≤ N) :
    basis i ∈ (system l).part g.1 := by
  obtain ⟨v,_,ev,_⟩ := basis_data h hg (system l) 0
  rw [← ev]
  exact emit_part h e l v

theorem lift_basis (h : Good b N) (hp : Fits D l p) (hg : l[i]? = some g) (e : g.1 ≤ N) :
    (lift h hp).lin g.1 (basis i) = p i := by
  obtain ⟨v,hv,ev,fv⟩ := basis_data h hg D p
  rw [← ev,lift_eval h hp e hv,fv]

theorem delta_basis (h : Good b N) (q : Legal b N l f) (hg : f[i]? = some g) :
    (delta h q).lin g.1 (basis i) = emit b g.1 l g.2 := by
  rw [delta,lift_basis h (q.fits h) hg (q g (List.mem_of_getElem? hg)).1,assigned_at b l hg]

end Free

end Barratt.Steen

end

/-! Replay of each elimination step. Only earlier degrees and already
verified larger pivots in the same degree can be used. -/
noncomputable section
namespace Barratt.Steen
open AS

namespace Free
open Space
variable {l f r : Frame} {g : ℕ × ℕ} {u z : Pack}
variable {b : Book} {t d n m a i j k v w N : ℕ}

def Hit (h : Good b N) (p : Legal b N l f) (t v : ℕ) :=
  ∃ x ∈ (system f).part t, (delta h p).lin t x = emit b t l v

namespace Hit
variable {h : Good b N} {p : Legal b N l f}

theorem zero (h : Good b N) (p : Legal b N l f) (t : ℕ) : Hit h p t 0 :=
  ⟨0,Submodule.zero_mem _,by rw [map_zero,(emit_binary ..).1]⟩

theorem xor (a : Hit h p t v) (c : Hit h p t w) : Hit h p t (v ^^^ w) := by
  obtain ⟨x,hx,ex⟩ := a
  obtain ⟨y,hy,ey⟩ := c
  exact ⟨x+y,Submodule.add_mem _ hx hy,by rw [map_add,ex,ey,(emit_binary ..).2]⟩

theorem square (h₁ : Hit h p t v) (e : t+a ≤ N) : Hit h p (t+a) (act b t a v l) := by
  obtain ⟨x,hx,ex⟩ := h₁
  exact ⟨_,(system f).raise hx a,by rw [emit_act h e,(delta h p).sq e hx,ex]⟩

theorem generator (h : Good b N) (p : Legal b N l f) (t i : ℕ) : Hit h p t (entry f t i) := by
  unfold entry
  cases e : f[i]? with
  | none => simp [zero]
  | some g =>
    simp only [Option.getD_some]
    split
    · rename_i r
      subst t
      exact ⟨_,basis_mem h e (p g (List.mem_of_getElem? e)).1,delta_basis h p e⟩
    exact zero ..

theorem collected {c : ℕ → ℕ} (a : ∀ i < n, Hit h p t (c (slice 11 v i))) :
    Hit h p t (combine c n v) := by
  induction n generalizing v with
  | zero => exact zero ..
  | succ n ih =>
    rw [combine]
    have q := a 0 (by omega)
    rw [slice,Nat.zero_mul,Nat.shiftRight_zero] at q
    apply xor q
    apply ih
    intro i hi
    have e : slice 11 (v >>> 11) i = slice 11 v (i+1) := by
      unfold slice
      congr 1
      apply Nat.eq_of_testBit_eq
      intro j
      simp only [Nat.testBit_shiftRight]
      rw [show 11+(i*11+j) = (i+1)*11+j by omega]
    rw [e]; exact a _ (by omega)

end Hit
end Free

namespace Pivots
open Free

variable {b : Book} {p : Pivots} {N t i : ℕ}

theorem success (h : Good b N) (r : Legal b N p.src p.gen)
    (g : ∀ d ≤ N, p.verify b d = true) (e : t ≤ N) (f : i < size b t p.src) :
    Hit h r t (p.pivot t i) := by
  induction t using Nat.strong_induction_on generalizing i with
  | h t ih =>
    have seedHit (a j : ℕ) : Hit h r t (p.seed b t a j) := by
      rw [seed]
      split
      · exact Hit.generator ..
      split
      · rename_i q
        simp only [Bool.and_eq_true,decide_eq_true_eq] at q
        have z := (ih (t-a) (by omega) (by omega) q.2).square
          (show t-a+a ≤ N by omega)
        rwa [Nat.sub_add_cancel q.1] at z
      exact Hit.zero ..
    suffices ∀ n i, i < size b t p.src → size b t p.src ≤ i+n → Hit h r t (p.pivot t i) by
      exact this _ i f (Nat.le_add_left _ _)
    intro n
    induction n with
    | zero => intro i hi le; omega
    | succ n sn =>
      intro j hj le
      have q := every_iff.mp (g t e) j hj
      simp only [check,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,every_iff,
        decide_eq_true_eq] at q
      rcases q with z|⟨⟨_,v⟩,eq⟩
      · rw [z]; exact Hit.zero ..
      rw [eq]
      apply Hit.xor (seedHit ..)
      apply Hit.collected
      intro k hk
      obtain ⟨lt,up⟩ := v k hk
      exact sn _ up (by omega)

end Pivots

end Barratt.Steen

end

/-! Distinct leading bits give an injection of the indicated binary
cube into the image of the differential. -/
noncomputable section
namespace Barratt.Steen
open AS

namespace Pivots
open Free
variable {b : Book} {p : Pivots} {N t i n m : ℕ}

theorem top (g : p.verify b t = true) (f : i < size b t p.src)
    (e : p.pivot t i ≠ 0) : p.pivot t i >>> i = 1 := by
  have q := every_iff.mp g i f
  simp only [check,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at q
  exact (q.resolve_left e).1.1

theorem short (g : p.verify b t = true) (f : i < size b t p.src)
    (e : p.pivot t i ≠ 0) : p.pivot t i < 2^(i+1) := by
  rw [add_comm,pow_add,← Nat.div_lt_iff_lt_mul (by positivity),← Nat.shiftRight_eq_div_pow,
    top g f e]
  decide

theorem contained (h : Good b N) (r : Legal b N p.src p.gen)
    (g : ∀ d ≤ N, p.verify b d = true) (e : t ≤ N) (f : n ≤ size b t p.src) :
    ∃ z : Fin (2 ^ p.count t n) → ℕ, Function.Injective z ∧
      ∀ i, z i < 2^n ∧ Hit h r t (z i) := by
  induction n with
  | zero =>
    rw [count,pow_zero]
    exact ⟨fun _ => 0,fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨Nat.zero_lt_one,Hit.zero ..⟩⟩
  | succ n ih =>
    obtain ⟨z,hz,gz⟩ := ih (by omega)
    rw [count]
    by_cases q : p.pivot t n = 0
    · rw [if_pos q,add_zero]
      exact ⟨z,hz,fun i => ⟨(gz i).1.trans_le
        (Nat.pow_le_pow_right (by decide) (by omega)),(gz i).2⟩⟩
    rw [if_neg q]
    let a : Fin (2^(p.count t n+1)) ≃ Fin (2^p.count t n) × Bool :=
      Fintype.equivOfCardEq (by simp [pow_succ])
    let y := fun x : Fin (2 ^ p.count t n) × Bool =>
      z x.1 ^^^ (if x.2 then p.pivot t n else 0)
    have upper (x : Fin (2 ^ p.count t n) × Bool) :
        y x >>> n = if x.2 then 1 else 0 := by
      unfold y
      rw [Nat.shiftRight_xor_distrib,
        Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt (gz x.1).1,Nat.zero_xor]
      split
      · exact top (g t e) f q
      simp
    have hy : Function.Injective y := by
      rintro ⟨x,b⟩ ⟨w,c⟩ eq
      have u := upper (x,b)
      rw [eq,upper] at u
      have k : b=c := by cases b <;> cases c <;> first | rfl | contradiction
      subst c
      have m := congrArg (fun v => v ^^^ (if b then p.pivot t n else 0)) eq
      simp only [y,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at m
      rw [hz m]
    refine ⟨y ∘ a,hy.comp a.injective,?_⟩
    intro x
    have d := gz (a x).1
    refine ⟨Nat.xor_lt_two_pow (d.1.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      ?_,Hit.xor d.2 ?_⟩
    · split
      · exact short (g t e) f q
      positivity
    split
    · exact success h r g e f
    exact Hit.zero ..

theorem lower (h : Good b N) (r : Legal b N p.src p.gen)
    (g : ∀ d ≤ N, p.verify b d = true) (e : t ≤ N) :
    ∃ y : Fin (2 ^ p.rank b t) → Pack,
      (∀ i, y i ∈ (system p.gen).part t) ∧ Function.Injective ((delta h r).lin t ∘ y) := by
  obtain ⟨z,hz,gz⟩ := contained h r g e le_rfl
  choose y hy ey using fun i => (gz i).2
  refine ⟨y,hy,?_⟩
  intro i j eq
  apply hz
  apply emit_inj h e (gz i).1 (gz j).1
  rw [← ey,← ey]; exact eq

end Pivots

end Barratt.Steen

end

/-! The two rank bounds add up to the number of ambient coordinates.
The chain condition therefore gives exactness. -/
noncomputable section
namespace Barratt.Steen
open AS

namespace Free
open Space
variable {l f r : Frame} {g : ℕ × ℕ} {u z : Pack}
variable {b : Book} {t d n m a i j k v w N : ℕ}

theorem full {ι : Type} [Fintype ι] (h : Good b N) (e : t ≤ N)
    (c : Fintype.card ι = 2 ^ size b t l) (y : ι → Pack) (hy : ∀ i, y i ∈ (system l).part t)
    (iy : Function.Injective y) (hu : u ∈ (system l).part t) : ∃ i, y i = u := by
  choose v hv eq using fun i => emit_surj h e (hy i)
  let d : ι ≃ Fin (2 ^ size b t l) := Fintype.equivOfCardEq (by rw [Fintype.card_fin,c])
  let g := fun i => d.symm ⟨v i,hv i⟩
  have ig : Function.Injective g := by
    intro i j w
    have r := congrArg Fin.val (d.symm.injective w)
    change v i = v j at r
    apply iy
    rw [← eq,← eq,r]
  obtain ⟨w,hw,ew⟩ := emit_surj h e hu
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective ig (d.symm ⟨w,hw⟩)
  have r := congrArg Fin.val (d.symm.injective hi)
  change v i = w at r
  exact ⟨i,by rw [← eq,r,ew]⟩

theorem onto (h : Good b N) (p : Legal b N l f)
    {step pivot : ℕ → ℕ → ℕ}
    (c : ∀ i ≤ N, (Pivots.mk l f step pivot).verify b i = true)
    (e : t ≤ N) (r : (Pivots.mk l f step pivot).rank b t = size b t l)
    (hu : u ∈ (system l).part t) :
    ∃ x ∈ (system f).part t, (delta h p).lin t x = u := by
  obtain ⟨y,hy,iy⟩ := Pivots.lower h p c e
  obtain ⟨i,hi⟩ := full h e (by rw [Fintype.card_fin,r])
    ((delta h p).lin t ∘ y) (fun i => (delta h p).send e (hy i)) iy hu
  exact ⟨_,hy i,hi⟩

def ExactAt (h : Good b N) (p : Legal b N l f) (q : Legal b N f r) (t : ℕ) :=
  ∀ x ∈ (system f).part t, (delta h p).lin t x = 0 ↔
    ∃ y ∈ (system r).part t, (delta h q).lin t y = x

theorem exact_at (h : Good b N) (p : Legal b N l f) (q : Legal b N f r)
    (c : r.all (chain b l f) = true)
    {s₁ v₁ s₂ v₂ : ℕ → ℕ → ℕ}
    (i₁ : ∀ i ≤ N, (Pivots.mk l f s₁ v₁).verify b i = true)
    (i₂ : ∀ i ≤ N, (Pivots.mk f r s₂ v₂).verify b i = true)
    (e : t ≤ N) (g : (Pivots.mk l f s₁ v₁).rank b t + (Pivots.mk f r s₂ v₂).rank b t = size b t f) :
    ExactAt h p q t := by
  obtain ⟨y,hy,iy⟩ := Pivots.lower h p i₁ e
  obtain ⟨z,hz,iz⟩ := Pivots.lower h q i₂ e
  let v := fun ij : Fin (2^(Pivots.mk l f s₁ v₁).rank b t) × Fin (2^(Pivots.mk f r s₂ v₂).rank b t) =>
    y ij.1 + (delta h q).lin t (z ij.2)
  have hv : ∀ i, v i ∈ (system f).part t := fun i =>
    Submodule.add_mem _ (hy i.1) ((delta h q).send e (hz i.2))
  have proj (i) : (delta h p).lin t (v i) = (delta h p).lin t (y i.1) := by
    unfold v
    rw [map_add,chain_zero h p q c e (hz _),add_zero]
  have iv : Function.Injective v := by
    intro i j hij
    have a := congrArg ((delta h p).lin t) hij
    rw [proj,proj] at a
    have d := iy a
    refine Prod.ext d (iz ?_)
    unfold v at hij
    rw [d] at hij
    exact add_left_cancel hij
  have all {u : Pack} := full (u := u) h e (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← pow_add,g])
    v hv iv
  intro x hx
  constructor
  · intro ht
    obtain ⟨i,hi⟩ := all hx
    obtain ⟨j,hj⟩ := all (Submodule.zero_mem _)
    have a : i.1 = j.1 := by
      apply iy
      simp only [Function.comp_apply,← proj,hi,hj,ht,map_zero]
    unfold v at hi hj
    rw [a] at hi
    refine ⟨z i.2 - z j.2,Submodule.sub_mem _ (hz _) (hz _),?_⟩
    rw [map_sub,← hi]
    have t' := congrArg (fun w => y j.1 + (delta h q).lin t (z i.2) - w) hj
    simpa only [add_sub_add_left_eq_sub,sub_zero] using t'
  · rintro ⟨w,hw,rfl⟩
    exact chain_zero h p q c e hw

end Free

end Barratt.Steen

end
