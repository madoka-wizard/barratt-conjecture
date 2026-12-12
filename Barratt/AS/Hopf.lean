import Barratt.AS.Coordinate

/-! Ordered evaluation of two disjoint maps on a suspension.
The triangle may also be parametrized by multiplication on the interval. -/
noncomputable section
namespace Barratt.AS.Hopf
open Based
open scoped unitInterval
attribute [local instance] Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2 based_nonempty

variable {P A B : Based}

structure Data (P A B : Based) where
  left : P.sus.Map A
  right : P.sus.Map B
  clash : ∀ x, left.f x = A.pt ∨ right.f x = B.pt

variable (b : Data P A B)

def step (h t s : I) := (t ⊓ s) ⊓ (h ⊔ t*s)

theorem step_zero (t s : I) : step 0 t s = t*s := by
  have e : t*s ≤ t := by
    exact (mul_le_mul_of_nonneg_left s.property.2 t.property.1).trans_eq (mul_one _)
  have f : t*s ≤ s := by
    exact (mul_le_mul_of_nonneg_right t.property.2 s.property.1).trans_eq (one_mul _)
  rw [step,sup_eq_right.mpr (show (0:I) ≤ t*s from (t*s).property.1),inf_eq_right.mpr (le_inf e f)]

theorem step_one (t s : I) : step 1 t s = t ⊓ s := by
  rw [step,sup_eq_left.mpr (show t*s ≤ (1:I) from (t*s).property.2),inf_eq_left.mpr (show t ⊓ s ≤ (1:I) from (t ⊓ s).property.2)]

theorem step_start (h s : I) : step h 0 s = 0 := by
  rw [step,inf_eq_left.mpr (show (0:I) ≤ s from s.property.1),inf_eq_left.mpr (show (0:I) ≤ h ⊔ 0*s from (h ⊔ 0*s).property.1)]

theorem step_end (h s : I) : step h 1 s = s := by
  rw [step,inf_eq_right.mpr (show s ≤ (1:I) from s.property.2),one_mul,inf_eq_left.mpr le_sup_right]

def sweep (h t s : I) (p : P.carrier) :=
  A.pair B (b.left.f (P.meridian (s,p)),b.right.f (P.meridian (step h t s,p)))

theorem sweep_dead (h t s : I) (p : P.carrier)
    (e : t = 0 ∨ t = 1 ∨ s = 0 ∨ s = 1 ∨ p = P.pt) :
    sweep b h t s p = (A.smash B).pt := by
  apply (A.smash_eq_base_iff B _ _).mpr
  rcases e with rfl|rfl|e
  · right
    rw [step_start,P.meridian_base _ _ (.inl rfl),b.right.base]
  · rw [step_end]
    exact b.clash _
  · left; rw [P.meridian_base _ _ e,b.left.base]

def window (h : I) : Window (Fin 2) P (A.smash B) where
  eval := ⟨fun z => sweep b h (z.1 0) (z.1 1) z.2,by unfold sweep step; fun_prop⟩
  side := by
    rintro t ⟨i,hi⟩ p
    apply sweep_dead
    fin_cases i
    · exact hi.imp_right Or.inl
    · exact .inr (.inr (hi.imp_right Or.inl))
  point := fun _ => sweep_dead _ _ _ _ _ (.inr (.inr (.inr (.inr rfl))))

variable [CompactSpace P.carrier] [T2Space P.carrier]

def test (h : I) : P.sus.sus.Map (A.smash B) := Frame.unroll 2 (window b h)

theorem test_apply (h t s : I) (p : P.carrier) :
    (test b h).f (P.sus.meridian (t,P.meridian (s,p))) = sweep b h t s p :=
  Frame.unroll_eval 2 (window b h) ![t,s] p

theorem test_start (t s : I) (p : P.carrier) :
    (test b 0).f (P.sus.meridian (t,P.meridian (s,p))) =
      A.pair B (b.left.f (P.meridian (s,p)),b.right.f (P.meridian (t*s,p))) := by
  rw [test_apply,sweep,step_zero]

theorem test_end (t s : I) (p : P.carrier) :
    (test b 1).f (P.sus.meridian (t,P.meridian (s,p))) = if t ≤ s then
      A.pair B (b.left.f (P.meridian (s,p)),b.right.f (P.meridian (t,p)))
      else (A.smash B).pt := by
  rw [test_apply,sweep,step_one]
  split
  · rename_i h; rw [inf_eq_left.mpr h]
  · rename_i h; rw [inf_eq_right.mpr (le_of_not_ge h)]
    exact (A.smash_eq_base_iff B _ _).mpr (b.clash _)

theorem test_equal {n : ℕ} (u : Red (A.smash B) F₂ n) :
    value (pull (test b 0).f u.co) = value (pull (test b 1).f u.co) := by
  exact (Frame.susp P 2).read_hom (w := window b 0) (z := window b 1) u
    ⟨fun z => sweep b z.1 (z.2.1 0) (z.2.1 1) z.2.2,by unfold sweep step; fun_prop⟩
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun h => (window b h).side) (fun h => (window b h).point)

end Barratt.AS.Hopf

end

/-! The partial contraction of a suspension is continuous away from
its base point. We use it only in products supported off the base point. -/
noncomputable section
namespace Barratt.AS.Hopf
open Based
open scoped unitInterval
attribute [local instance] Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2 based_nonempty

variable {P A B : Based}

open Set Topology Filter Classical

theorem pick_cont {E T : Type} [TopologicalSpace E] [TopologicalSpace T]
    [CompactSpace E] [T2Space T] {q : C(E,T)} {z : T} (c : Collapse q z) (x : T)
    (hx : x ≠ z) : ContinuousAt (Function.surjInv c.onto) x := by
  apply continuousAt_def.mpr
  intro S hs
  obtain ⟨V,hV,e⟩ := Collapse.around (q := q) isOpen_interior
    (y := x) (S := interior S) (by
      intro y hy
      have g := c.off y (Function.surjInv c.onto x)
        (hy.trans (Function.surjInv_eq c.onto x).symm)
      rw [g.resolve_left (by rwa [hy])]
      exact mem_interior_iff_mem_nhds.mpr hs)
  filter_upwards [hV] with y hy
  change Function.surjInv c.onto y ∈ S
  exact interior_subset (e (show Function.surjInv c.onto y ∈ q ⁻¹' V by
    rwa [mem_preimage,Function.surjInv_eq c.onto]))

def polar (P : Based) (p : I × P.sus.carrier) : P.sus.carrier :=
  let w := Function.surjInv (sus_collapse P).onto p.2
  if p.2 = P.sus.pt then P.sus.pt else P.meridian (p.1*w.1,w.2)

theorem polar_eq (t : I) (x : P.sus.carrier) (h : x ≠ P.sus.pt) :
    polar P (t,x) = P.meridian (t*(Function.surjInv (sus_collapse P).onto x).1,
      (Function.surjInv (sus_collapse P).onto x).2) := if_neg h

theorem polar_start (P : Based) : polar P ∘ endAt P.sus 0 = fun _ => P.sus.pt := by
  funext x
  change polar P (0,x) = _
  unfold polar
  split
  · rfl
  · dsimp only; rw [zero_mul]; exact P.meridian_base _ _ (.inl rfl)

theorem polar_end (P : Based) : polar P ∘ endAt P.sus 1 = id := by
  funext x
  by_cases e : x = P.sus.pt
  · exact (if_pos e).trans e.symm
  · rw [Function.comp_apply,show endAt P.sus 1 x = (1,x) from rfl,polar_eq _ _ e,one_mul]
    exact Function.surjInv_eq (sus_collapse P).onto x

variable [CompactSpace P.carrier] [T2Space P.carrier]

theorem polar_cont (t : I) {x : P.sus.carrier} (h : x ≠ P.sus.pt) :
    ContinuousAt (polar P) (t,x) := by
  have g : ContinuousAt (Function.surjInv (sus_collapse P).onto ∘ Prod.snd)
      (t,x) := (pick_cont (sus_collapse P) x h).comp continuous_snd.continuousAt
  have e := P.meridian.continuous.continuousAt.comp
    ((continuous_fst.continuousAt.mul g.fst).prodMk_nhds g.snd)
  apply ContinuousAt.congr e
  filter_upwards [(continuous_snd.tendsto (t,x)).eventually (eventually_ne_nhds h)] with z hz
  exact (polar_eq _ _ hz).symm

theorem test_polar (b : Data P A B) :
    (test b 0).f ∘ P.sus.meridian =
      fun z => A.pair B (b.left.f z.2,b.right.f (polar P z)) := by
  funext ⟨t,x⟩
  by_cases e : x = P.sus.pt
  · rw [Function.comp_apply,P.sus.meridian_base _ _ (.inr (.inr e)),(test b 0).base]
    exact ((A.smash_eq_base_iff B _ _).mpr (.inl ((congrArg b.left.f e).trans b.left.base))).symm
  let w := Function.surjInv (sus_collapse P).onto x
  have h : P.meridian (w.1,w.2) = x := Function.surjInv_eq _ _
  rw [Function.comp_apply,polar_eq _ _ e]
  exact ((congrArg (fun y => (test b 0).f (P.sus.meridian (t,y))) h.symm).trans
    (test_start b _ _ _)).trans (congrArg (fun y =>
      A.pair B (b.left.f y,b.right.f (P.meridian (t*w.1,w.2)))) h)

end Barratt.AS.Hopf

end

/-! A primitive of the ordered external product on the cylinder.
The lower letter prevents any contribution from the discontinuity of polar. -/
noncomputable section
namespace Barratt.AS.Hopf
open Based
open scoped unitInterval
attribute [local instance] Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2 based_nonempty

variable {P A B : Based}

open Filter

theorem const_germ {E T : Type} [TopologicalSpace T] {x : T} {u : Co T F₂}
    (h : Germ x u) : pull (fun _ : E => x) u = 0 := by
  obtain ⟨S,hs,h⟩ := h
  funext l
  exact h _ (by simp [mem_of_mem_nhds hs])

theorem d_binary {E : Type} {u v : Co E F₂} (hu : u [] = 0) (hv : v [] = 0) :
    d (cup u v) = cup (d u) v + cup u (d v) := by
  simpa only [higher_zero] using d_low u v hu hv

theorem product_germ {E : Type} [TopologicalSpace E] {x : E} {u v w : Co E F₂}
    (hu : u [] = 0) (hw : w [] = 0) (h : Germ x (d u)) (e : Germ x (v-d w)) :
    Germ x (cup u v - d (cup u w)) := by
  rw [d_binary hu hw,add_comm,← sub_sub,← cup_sub_right]
  exact (e.cup_right _).sub (h.cup_left _)

variable [CompactSpace P.carrier] [T2Space P.carrier]
  [CompactSpace A.carrier] [T2Space A.carrier] [CompactSpace B.carrier] [T2Space B.carrier]
  (b : Data P A B) {n m : ℕ} (u : Red A F₂ n) (v : Red B F₂ m)

def onCylinder (w : Co P.sus.carrier F₂) : Co (I × P.sus.carrier) F₂ :=
  cup (pull Prod.snd (pull b.left.f u.co)) (pull (polar P) w)

theorem product_pull :
    Null (pull P.sus.meridian (pull (test b 0).f (u.smash v).co) -
      onCylinder b u (pull b.right.f v.co)) := by
  rintro ⟨t,x⟩
  by_cases e : x = P.sus.pt
  · subst x
    refine Germ.sub (Germ.pull (f := P.sus.meridian) ?_ P.sus.meridian.continuous.continuousAt)
      ((Germ.pull (f := Prod.snd) (Red.pre b.left u).base continuous_snd.continuousAt).cup_left _)
    rw [P.sus.meridian_base _ _ (.inr (.inr rfl))]
    exact (Red.pre (test b 0) (u.smash v)).base
  let f : I × P.sus.carrier → A.carrier × B.carrier := fun z =>
    (b.left.f z.2,b.right.f (polar P z))
  have g : ContinuousAt f (t,x) :=
    (b.left.f.continuous.continuousAt.comp continuous_snd.continuousAt).prodMk_nhds
      (b.right.f.continuous.continuousAt.comp (polar_cont _ e))
  have h := Germ.pull ((u.smash_pull v) (f (t,x))) g
  rw [pull_sub,pull_pull,cross,pull_cup,pull_pull,pull_pull] at h
  rw [pull_pull,test_polar,onCylinder,pull_pull,pull_pull]
  exact h

theorem product_primitive {w : Co P.sus.carrier F₂} (hw : Germ P.sus.pt w)
    (he : Null (pull b.right.f v.co - d w)) :
    Null (pull P.sus.meridian (pull (test b 0).f (u.smash v).co) - d (onCylinder b u w)) := by
  apply (product_pull b u v).chain
  rintro ⟨t,x⟩
  by_cases e : x = P.sus.pt
  · subst x
    have hg : Germ (t,P.sus.pt) (pull Prod.snd (pull b.left.f u.co)) :=
      Germ.pull (f := Prod.snd) (Red.pre b.left u).base continuous_snd.continuousAt
    exact (hg.cup_left _).sub (hg.cup_left _).d
  apply product_germ (show pull Prod.snd (pull b.left.f u.co) [] = 0 from u.base.nil)
    (show pull (polar P) w [] = 0 from hw.nil)
    (((Red.pre b.left u).closed.pull continuous_snd) (t,x))
  rw [d_pull,← pull_sub]
  exact Germ.pull (he _) (polar_cont _ e)

end Barratt.AS.Hopf

end

/-! The ordered evaluation vanishes if the primitive product
on the attaching suspension is exact. -/
noncomputable section
namespace Barratt.AS.Hopf
open Based
open scoped unitInterval
attribute [local instance] Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2 based_nonempty

variable {P A B : Based}

variable [CompactSpace P.carrier] [T2Space P.carrier]
  [CompactSpace A.carrier] [T2Space A.carrier] [CompactSpace B.carrier] [T2Space B.carrier]
  (b : Data P A B) {n m : ℕ} (u : Red A F₂ n) (v : Red B F₂ m)

theorem test_exact (c : PointCollar P) {w : Co P.sus.carrier F₂}
    (hw : Germ P.sus.pt w) (he : Null (pull b.right.f v.co - d w))
    (hf : Exact (cup (pull b.left.f u.co) w)) :
    Exact (pull (test b 1).f (u.smash v).co) := by
  rw [← zero_value,← test_equal,zero_value]
  have h₀ : pull (endAt P.sus 0) (onCylinder b u w) = 0 := by
    rw [onCylinder,pull_cup,pull_pull (endAt _ _) (polar P),polar_start,
      const_germ hw,cup_zero]
  have h₁ : Exact (pull (endAt P.sus 1) (onCylinder b u w)) := by
    rw [onCylinder,pull_cup,pull_pull (endAt _ _) (polar P),polar_end,pull_id,
      pull_pull (endAt _ _) Prod.snd,show Prod.snd ∘ endAt P.sus 1 = id from rfl,pull_id]
    exact hf
  have hs : pull (side P.sus) (onCylinder b u w) = 0 := by
    rw [onCylinder,pull_cup,pull_pull (side _) Prod.snd,
      show Prod.snd ∘ side P.sus = fun _ => P.sus.pt from rfl,
      const_germ (show Germ P.sus.pt (pull b.left.f u.co) from (Red.pre b.left u).base),zero_cup]
  obtain ⟨z,hz,ga,gb⟩ := top_correct h₀ hs h₁
  exact sus_primitive c.sus (Red.pre (test b 0) (u.smash v)).closed
    (Red.pre (test b 0) (u.smash v)).base (w := z)
    (by rw [hz]; exact product_primitive b u v hw he) ga gb

end Barratt.AS.Hopf

end

/-! The cone-cup comparison. Restrict a primitive of the cup
to the bottom and compare with a product primitive on the cone. -/
noncomputable section
namespace Barratt.AS.Hopf
open Based
open scoped unitInterval
attribute [local instance] Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2 based_nonempty

variable {P A B : Based}

open Cone
variable {K L : Based} [CompactSpace K.carrier] (a : K.Map L)
  {n m r : ℕ} (u : Red (model a) F₂ n) (v : Red (model a) F₂ m)

omit [CompactSpace K.carrier] in
theorem cylinder_difference {h : Co (model a).carrier F₂}
    (hh : Null (cup u.co v.co - d h))
    {w : Co (I × K.carrier) F₂} (hn : w [] = 0)
    (hw : Null (pull (top (Rel a)) v.co - d w)) :
    Closed (pull (top (Rel a)) h - cup (pull (top (Rel a)) u.co) w) := by
  have g : Null (cup (pull (top (Rel a)) u.co) (pull (top (Rel a)) v.co) -
      d (cup (pull (top (Rel a)) u.co) w)) := fun x =>
    product_germ u.base.nil hn ((u.closed.pull (top (Rel a)).continuous) x) (hw x)
  have e := hh.pull (top (Rel a)).continuous
  rw [pull_sub,pull_cup,← d_pull] at e
  unfold Closed
  rw [d_sub]
  exact e.flip.chain g

omit [CompactSpace K.carrier] in
theorem floor_product {h : Co (model a).carrier F₂}
    (hh : Null (cup u.co v.co - d h))
    (hf : Null (cup (pull (base a).f u.co) (pull (base a).f v.co))) :
    Closed (pull (base a).f h) := by
  have g := hh.pull (base a).f.continuous
  rw [pull_sub,pull_cup,← d_pull] at g
  exact g.flip.finish hf

theorem start_product (ht : Germ (tip a) u.co)
    {h : Co (model a).carrier F₂} (hg : Germ (tip a) h)
    (hh : Null (cup u.co v.co - d h)) (he : Exact (pull (base a).f h))
    {w : Co (I × K.carrier) F₂} (hn : w [] = 0)
    (hw : Null (pull (top (Rel a)) v.co - d w)) :
    Exact (cup (pull a.f (pull (base a).f u.co)) (pull (endAt K 0) w)) := by
  have hc := cylinder_difference a u v hh hn hw
  have e : (endAt K 0).Homotopic (endAt K 1) :=
    ⟨{ toFun := id
       continuous_toFun := continuous_id
       map_zero_left := fun _ => rfl
       map_one_left := fun _ => rfl }⟩
  have g := (hc.homotopy_iff e).mpr (by
    rw [pull_sub,pull_cup,pull_pull,pull_pull,
      show top (Rel a) ∘ endAt K 1 = fun _ => tip a from funext (top_end a),
      const_germ hg,const_germ ht,zero_cup,sub_zero]
    exact Null.zero.exact)
  rw [pull_sub,pull_cup,pull_pull,pull_pull,
    show top (Rel a) ∘ endAt K 0 = (base a).f ∘ a.f from funext (top_start a),
    ← pull_pull,← pull_pull] at g
  exact g.iff_of_sub.mp (he.pull a.f.continuous)

theorem cone_primitive (size : n + m = r+1) (ha : Vanishes L.carrier F₂ r)
    (ht : Germ (tip a) u.co)
    (hf : Null (cup (pull (base a).f u.co) (pull (base a).f v.co)))
    (e : Exact (cup u.co v.co)) :
    ∃ w, Germ K.pt w ∧ Null (pull a.f (pull (base a).f v.co) - d w) ∧
      Exact (cup (pull a.f (pull (base a).f u.co)) w) := by
  have hl := cup_len_aux n m u.dim v.dim
  rw [size] at hl
  obtain ⟨h,lh,hg,hh⟩ := e.relative hl (ht.cup_left _)
  have he := ha _ (lh.pull _) (floor_product a u v hh hf)
  have hb : Germ ((0:I),K.pt) (pull (top (Rel a)) v.co) := by
    refine Germ.pull ?_ (Cone.top (Rel a)).continuous.continuousAt
    rw [top_start,a.base,(base a).base]; exact v.base
  obtain ⟨w,gw,hw⟩ := (cylinder v.closed).based_primitive hb
  refine ⟨pull (endAt K 0) w,Germ.pull gw (endAt K 0).continuous.continuousAt,?_,
    start_product a u v ht hg hh he gw.nil hw⟩
  have h₀ := hw.pull (endAt K 0).continuous
  rw [pull_sub,pull_pull,
    show top (Rel a) ∘ endAt K 0 = (base a).f ∘ a.f from funext (top_start a),
    ← pull_pull,← d_pull] at h₀
  exact h₀

end Barratt.AS.Hopf

end

/-! Cup products on an attaching cone compute the ordered test
when the lower space has no ambiguity in the preceding degree. -/
noncomputable section
namespace Barratt.AS.Hopf
open Based
open scoped unitInterval
attribute [local instance] Based.smash_compact Based.smash_t2 Based.sus_compact Based.sus_t2
  Based.susp_compact Based.susp_t2 based_nonempty

variable {P A B : Based}

open Cone
variable {L : Based} {n m r : ℕ}

theorem extend_red {K : Based} (a : K.Map L) (u : Red L F₂ n)
    (h : Vanishes K.carrier F₂ n) :
    ∃ U : Red (model a) F₂ n, pull (base a).f U.co = u.co ∧ Germ (tip a) U.co := by
  obtain ⟨w,hw,hg,he⟩ := (h _ (u.dim.pull a.f) (u.closed.pull a.f.continuous)).relative
    (u.dim.pull _) (Red.pre a u).base
  exact ⟨⟨extend (data a) u w,extend_len _ _ _ hw,extend_closed _ _ _ he,
      extend_base _ _ _ hg.nil⟩,extend_lower _ _ _ hg.nil,near_tip _ _ _ _ rfl⟩

theorem disjoint_cup {E : Based} (p : E.Map A) (q : E.Map B)
    (cut : ∀ x, p.f x = A.pt ∨ q.f x = B.pt)
    (u : Red A F₂ n) (v : Red B F₂ m) :
    Null (cup (pull p.f u.co) (pull q.f v.co)) := by
  intro x
  rcases cut x with e|e
  · exact (Germ.pull (f := p.f) (by rw [e]; exact u.base) p.f.continuous.continuousAt).cup_left _
  · exact (Germ.pull (f := q.f) (by rw [e]; exact v.base) q.f.continuous.continuousAt).cup_right _

variable [CompactSpace P.carrier] [T2Space P.carrier]
  [CompactSpace A.carrier] [T2Space A.carrier] [CompactSpace B.carrier] [T2Space B.carrier]
  (a : P.sus.Map L) (p : L.Map A) (q : L.Map B) (cut : ∀ x, p.f x = A.pt ∨ q.f x = B.pt)
  (u : Red A F₂ n) (v : Red B F₂ m)

def colored : Data P A B :=
  ⟨thenMap a p,thenMap a q,fun x => cut (a.f x)⟩

theorem compare (c : PointCollar P) (size : n+m = r+1) (ha : Vanishes L.carrier F₂ r)
    (U : Red (model a) F₂ n) (V : Red (model a) F₂ m)
    (hu : pull (base a).f U.co = pull p.f u.co) (hv : pull (base a).f V.co = pull q.f v.co)
    (ht : Germ (tip a) U.co) (he : Exact (cup U.co V.co)) :
    Exact (pull (test (colored a p q cut) 1).f (u.smash v).co) := by
  have g : Null (cup (pull (base a).f U.co) (pull (base a).f V.co)) := by
    rw [hu,hv]; exact disjoint_cup p q cut u v
  obtain ⟨w,hw,h,h'⟩ := cone_primitive a U V size ha ht g he
  rw [hv,pull_pull] at h
  rw [hu,pull_pull] at h'
  exact test_exact _ _ _ c hw h h'

end Barratt.AS.Hopf

end
