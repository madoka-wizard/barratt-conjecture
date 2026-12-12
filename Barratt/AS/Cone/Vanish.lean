import Barratt.AS.Force
import Barratt.AS.Raise

/-! Mapping cones with the base point on the lower space. The base
line of the cone is kept, so that its two open pieces retract onto
the bottom and the tip and their overlap onto the attaching space. -/
noncomputable section
namespace Barratt.AS.Cone
open CubeMap
open scoped unitInterval

variable {K L D : Based} (a : K.Map L)

abbrev model : Based := ⟨Quot (Rel a),lower (Rel a) L.pt⟩
def data : Data a (Rel a) := ⟨fun _ _ h => h⟩
def base : L.Map (model a) := ⟨lower (Rel a),rfl⟩
def tip : (model a).carrier := top (Rel a) (1,K.pt)

theorem compact [CompactSpace K.carrier] [CompactSpace L.carrier] :
    CompactSpace (model a).carrier := Quot.compactSpace (r := Rel a)

theorem top_start (x : K.carrier) : top (Rel a) (0,x) = (base a).f (a.f x) :=
  Quot.sound (.attach x)

theorem top_end (x : K.carrier) : top (Rel a) (1,x) = tip a :=
  Quot.sound (.tip _ _)

theorem contract :
    ((base a).f.comp a.f).Homotopic (ContinuousMap.const _ (tip a)) :=
  ⟨{ toFun := top (Rel a)
     continuous_toFun := (top _).continuous
     map_zero_left := top_start a
     map_one_left := top_end a }⟩

def glue (f : L.Map D) (g : C(I × K.carrier,D.carrier))
    (h₀ : ∀ x, g (0,x) = f.f (a.f x)) (h₁ : ∀ x, g (1,x) = D.pt) :
    (model a).Map D where
  f := ⟨Quot.lift (Sum.elim f.f g) (by
    intro x y he
    cases he with
    | attach z => exact h₀ z
    | tip z w => exact (h₁ z).trans (h₁ w).symm),
    continuous_quot_lift _ (f.f.continuous.sumElim g.continuous)⟩
  base := f.base

variable {N : Type} [Nonempty N] [DecidableEq N] (i : N) (k : ℕ)

abbrev Over := model (degreeMap i k)
abbrev floor := base (degreeMap i k)

def panel : C(I × (sphere N).carrier,(moore i k).carrier) := by
  let L : C((N → I) × I,(moore i k).carrier) :=
    ⟨fun p => Quot.mk (CubeMap.Rel i k) (.inr (p.2,p.1)),
      continuous_quot_mk.comp (continuous_inr.comp continuous_swap)⟩
  have hb (x : N → I) (hx : x ∈ Cube.boundary N) (s : I) :
      L.curry x s = (moore i k).pt := Quot.sound (.side s x hx)
  let A : C((sphere N).carrier,C(I,(moore i k).carrier)) :=
    ⟨Quot.lift L.curry (fun x y h => ContinuousMap.ext fun s =>
      (hb x h.1 s).trans (hb y h.2 s).symm),continuous_quot_lift _ L.curry.continuous⟩
  exact ⟨fun z => A z.2 z.1,by fun_prop⟩

def squeeze : (Over i k).Map (moore i k) := by
  apply glue _ (CubeMap.lower i k) (panel i k)
  · intro x
    exact Quot.inductionOn x (fun y => Quot.sound (.attach y))
  · intro x
    exact Quot.inductionOn x (fun y => Quot.sound (.tip y))

theorem squeeze_floor (x : (sphere N).carrier) :
    (squeeze i k).f ((floor i k).f x) = (CubeMap.lower i k).f x := rfl

theorem squeeze_top (s : I) (x : N → I) :
    (squeeze i k).f (top (Rel (degreeMap i k)) (s,universal x)) =
      Quot.mk (CubeMap.Rel i k) (.inr (s,x)) := rfl

end Barratt.AS.Cone

end

/-! Exactness on the cylinder relative to its end faces, and
reduction of a mapping-cone cocycle to zero on the bottom and tip. -/
noncomputable section
namespace Barratt.AS.Cone
open Filter Set Topology
open scoped unitInterval

variable {K L : Based} {a : K.Map L} {R : Type} [Ring R] {n : ℕ}

theorem periphery {v : Co (I × K.carrier) R} (hv : Exact v) (hl : Len (n+3) v)
    (hz : Null (pull (endAt K 0) v)) (ht : Null (pull (endAt K 1) v))
    (hk : Vanishes K.carrier R (n+1)) :
    ∃ z, Null (v - d z) ∧ (∀ t : I, t = 0 ∨ t = 1 → Null (pull (Prod.mk t) z)) := by
  obtain ⟨w,hw,he⟩ := hv.primitive hl
  have hc (t : I) (h : Null (pull (endAt K t) v)) :
      Closed (pull (endAt K t) w) := by
    have e := he.pull (endAt K t).continuous
    rw [pull_sub,← d_pull] at e
    unfold Closed; simpa only [sub_sub_cancel] using h.sub e
  obtain ⟨x,hx,ex⟩ := (hk _ (hw.pull _) (hc 0 hz)).primitive (hw.pull _)
  obtain ⟨y,hy,ey⟩ := (hk _ (hw.pull _) (hc 1 ht)).primitive (hw.pull _)
  have hn : (y-x) [] = 0 := (hy.sub hx) [] (by simp)
  let c := pull (Prod.snd : I × K.carrier → K.carrier) x + ramp (y-x)
  have h₀ : pull (Prod.mk (0:I)) c = x := by
    change pull (Prod.mk (0:I)) (pull Prod.snd x) + pull (Prod.mk (0:I)) (ramp (y-x)) = _
    rw [pull_pull,ramp_zero hn,add_zero]
    exact pull_id x
  have h₁ : pull (Prod.mk (1:I)) c = y := by
    change pull (Prod.mk (1:I)) (pull Prod.snd x) + pull (Prod.mk (1:I)) (ramp (y-x)) = _
    rw [pull_pull,ramp_one,show Prod.snd ∘ Prod.mk (1:I) = (id : K.carrier → K.carrier) from rfl,
      pull_id,add_sub_cancel]
  refine ⟨w - d c,by rw [d_sub,d_d,sub_zero]; exact he,?_⟩
  rintro t (rfl|rfl)
  · rw [pull_sub,← d_pull,h₀]; exact ex
  · rw [pull_sub,← d_pull,h₁]; exact ey

variable {u : Co (model a).carrier R}

theorem reduce_bottom (hu : Closed u) (hl : Len (n+2) u)
    (he : Exact (pull (base a).f u)) :
    ∃ v, Closed v ∧ Len (n+2) v ∧ Germ (tip a) v ∧
      Null (pull (base a).f v) ∧ Exact (u-v) := by
  obtain ⟨b,hb,hg,hd⟩ := hu.based (tip a)
  let c := part (n+2) b
  have hc : Closed c := by
    unfold c Closed
    rw [d_part]; exact (Null.part hb _)
  have ec : Exact (u-c) := by
    obtain ⟨w,ew⟩ := hd
    refine ⟨part (n+1) w,?_⟩
    have e := ew.part (n+2)
    rwa [part_sub,part_sub,hl.part,← d_part] at e
  have hc' := ec.pull (base a).f.continuous
  rw [pull_sub] at hc'
  obtain ⟨w,hw,ew⟩ := (hc'.iff_of_sub.mp he).primitive ((part_len _ _).pull _)
  let g := gate (main (data a)) (pull (retract (data a)) w)
  have eg : pull (base a).f g = w := by
    unfold g
    rw [gate_pull,pull_pull]
    change gate _ (pull id w) = w
    rw [pull_id]
    funext l
    rw [gate,if_pos]
    intro x _
    change ((0:I) : ℝ) < 2/3
    norm_num
  have bg : Germ (tip a) g := by
    apply gate_outside
    · have h : 2/3 < (height (data a) (tip a) : ℝ) := by
        change 2/3 < ((1:I) : ℝ); norm_num
      apply mem_of_superset ((isOpen_lt continuous_const (height_cont (data a))).mem_nhds h)
      exact fun y hx => not_lt_of_ge (le_of_lt (show 2/3 < (height (data a) y : ℝ) from hx))
    · exact hw [] (by simp)
  refine ⟨c-d g,hc.sub (Exact.d _).closed,(part_len _ _).sub (gate_len (hw.pull _) _).d,
    (hg.part _).sub bg.d,?_,?_⟩
  · rw [pull_sub,← d_pull,eg]; exact ew
  · rw [sub_sub_eq_add_sub,add_sub_right_comm]; exact ec.add (Exact.d _)

theorem cylinder [CompactSpace K.carrier] (hu : Closed u) : Exact (pull (top (Rel a)) u) := by
  let c : C(I × K.carrier,(model a).carrier) := ContinuousMap.const _ (tip a)
  have h : c.Homotopic (top (Rel a)) := by
    refine ⟨{ toFun := fun p => top (Rel a) (unitInterval.symm p.1 ⊔ p.2.1,p.2.2)
              continuous_toFun := by fun_prop
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · intro p
      rw [unitInterval.symm_zero,show (1:I) ⊔ p.1 = 1 from sup_eq_left.mpr p.1.property.2]
      exact top_end a _
    · intro p
      rw [unitInterval.symm_one,show (0:I) ⊔ p.1 = p.1 from sup_eq_right.mpr p.1.property.1]
  exact (hu.homotopy_iff h).mp (hu.constant _)

end Barratt.AS.Cone

end

/-! Compact mapping cones of Hausdorff compacta are Hausdorff.
The two partial coordinates separate points at any common height. -/
noncomputable section
namespace Barratt.AS.Cone
open Filter Topology
open scoped unitInterval

variable {K L : Based} (a : K.Map L)

theorem at_floor (x : Quot (Rel a)) (h : height (data a) x = 0) :
    x = (base a).f (retract (data a) x) := by
  revert h
  refine Quot.inductionOn x ?_
  rintro (z|⟨t,z⟩) e
  · rfl
  · change t = 0 at e
    subst t
    change top (Rel a) (0,z) = (base a).f (retract (data a) (top (Rel a) (0,z)))
    rw [retract_top _ zero_ne_one,top_start]

theorem at_tip (x : Quot (Rel a)) (h : height (data a) x = 1) :
    x = tip a := by
  revert h
  refine Quot.inductionOn x ?_
  rintro (z|⟨t,z⟩) e
  · exact (zero_ne_one e).elim
  · change t = 1 at e
    subst t; exact top_end a z

theorem at_middle (x : Quot (Rel a)) (h : height (data a) x ≠ 0)
    (e : height (data a) x ≠ 1) :
    x = top (Rel a) (height (data a) x,angular (data a) x) := by
  revert h e
  refine Quot.inductionOn x ?_
  rintro (z|⟨t,z⟩) k l
  · exact (k rfl).elim
  · exact congrArg (fun y => top (Rel a) (t,y)) (angular_top (data a) (t := t) k l z).symm

theorem t2 [T2Space K.carrier] [T2Space L.carrier] : T2Space (model a).carrier := by
  change T2Space (Quot (Rel a))
  apply t2_iff_nhds.mpr
  intro x y he
  have matchAt {T : Type} [TopologicalSpace T] [T2Space T] {g : Quot (Rel a) → T}
      (hx : ContinuousAt g x) (hy : ContinuousAt g y) : g x = g y :=
    tendsto_nhds_unique (hx.mono_left (inf_le_left (b := 𝓝 y)))
      (hy.mono_left inf_le_right)
  have eq := matchAt (height (data a)).continuous.continuousAt
    (height (data a)).continuous.continuousAt
  by_cases h : height (data a) x = 1
  · exact (at_tip a x h).trans (at_tip a y (eq.symm.trans h)).symm
  have hy : height (data a) y ≠ 1 := eq ▸ h
  by_cases e : height (data a) x = 0
  · exact (at_floor a x e).trans ((congrArg (base a).f
      (matchAt (retract_cont _ h) (retract_cont _ hy))).trans
      (at_floor a y (eq.symm.trans e)).symm)
  have ey : height (data a) y ≠ 0 := eq ▸ e
  exact (at_middle a x e h).trans ((congrArg (top (Rel a))
    (Prod.ext eq (matchAt (angular_cont _ e h) (angular_cont _ ey hy)))).trans
    (at_middle a y ey hy).symm)

end Barratt.AS.Cone

end

/-! A deformation constant in the radial coordinate next to both
faces of an unreduced mapping cone. -/
noncomputable section
namespace Barratt.AS.Cone
open Filter Set Topology
open scoped unitInterval

variable {K L : Based} (a : K.Map L)

def stretch : C(Quot (Rel a),C(I,Quot (Rel a))) := by
  let f : C(L.carrier × I,Quot (Rel a)) := (lower (Rel a)).comp ⟨Prod.fst,continuous_fst⟩
  let g : C((I × K.carrier) × I,Quot (Rel a)) :=
    ⟨fun z => top (Rel a) (Collar.expand (z.1.1,z.2),z.1.2),by fun_prop⟩
  refine ⟨Quot.lift (Sum.elim f.curry g.curry) ?_,
    continuous_quot_lift _ (f.curry.continuous.sumElim g.curry.continuous)⟩
  intro x y he
  apply ContinuousMap.ext
  intro t
  cases he with
  | attach z =>
    change top (Rel a) (Collar.expand (0,t),z) = (base a).f (a.f z)
    rw [Collar.expand_left,top_start]
  | tip z w =>
    change top (Rel a) (Collar.expand (1,t),z) = top (Rel a) (Collar.expand (1,t),w)
    rw [Collar.expand_right,top_end,top_end]

def flat : C(Quot (Rel a),Quot (Rel a)) := ⟨fun x => stretch a x 1,by fun_prop⟩

theorem flat_homotopic : (flat a).Homotopic (ContinuousMap.id _) := by
  apply ContinuousMap.Homotopic.symm
  refine ⟨{ toFun := fun p => stretch a p.2 p.1
            continuous_toFun := by fun_prop
            map_zero_left := ?_
            map_one_left := fun _ => rfl }⟩
  intro x
  refine Quot.inductionOn x ?_
  rintro (y|⟨t,z⟩)
  · rfl
  · change top (Rel a) (Collar.expand (t,0),z) = top (Rel a) (t,z)
    rw [Collar.expand_zero]

def polar (x : Quot (Rel a)) := (expandEnd (height (data a) x),angular (data a) x)

theorem flat_at (x : Quot (Rel a)) (h : height (data a) x ≠ 0) :
    flat a x = top (Rel a) (polar a x) := by
  revert h
  refine Quot.inductionOn x ?_
  rintro (y|⟨t,z⟩) ht
  · exact (ht rfl).elim
  change top (Rel a) (Collar.expand (t,1),z) =
    top (Rel a) (Collar.expand (t,1),angular (data a) (top (Rel a) (t,z)))
  by_cases e : t = 1
  · rw [e,Collar.expand_right,top_end,top_end]
  · rw [angular_top (data a) (t := t) ht e]

theorem flat_low (x : Quot (Rel a)) (h : (height (data a) x : ℝ) ≤ 1/4) :
    flat a x = (base a).f (retract (data a) x) := by
  revert h
  refine Quot.inductionOn x ?_
  rintro (y|⟨t,z⟩) ht
  · rfl
  change (t : ℝ) ≤ 1/4 at ht
  have hn : t ≠ 1 := by intro e; rw [e] at ht; norm_num at ht
  change top (Rel a) (Collar.expand (t,1),z) = (base a).f (retract (data a) (top (Rel a) (t,z)))
  rw [Collar.expand_left_end _ ht,top_start,retract_top _ hn]

theorem flat_high (x : Quot (Rel a)) (h : 3/4 ≤ (height (data a) x : ℝ)) :
    flat a x = tip a := by
  have hn : height (data a) x ≠ 0 := by intro e; rw [e] at h; norm_num at h
  rw [flat_at _ x hn]
  unfold polar
  rw [show expandEnd (height (data a) x) = 1 from Collar.expand_right_end _ h,top_end]

variable {R : Type} [Ring R]

theorem straight {v : Co (I × K.carrier) R}
    (h : ∀ t : I, t = 0 ∨ t = 1 → Null (pull (Prod.mk t) v)) :
    ∃ z, Null (z-v) ∧ (∀ t : I, t = 0 ∨ t = 1 → pull (Prod.mk t) z = 0) := by
  let w := v - pull Prod.snd (pull (Prod.mk (0:I)) v)
  have he : Null (w-v) := by
    unfold w; rw [sub_right_comm,sub_self,zero_sub]
    exact ((h _ (.inl rfl)).pull continuous_snd).neg
  have hz : pull (Prod.mk (0:I)) w = 0 := by
    unfold w; rw [pull_sub,pull_pull (Prod.mk (0:I)) Prod.snd,
      show Prod.snd ∘ Prod.mk (0:I) = (id : K.carrier → K.carrier) from rfl,pull_id,sub_self]
  let b := pull (Prod.mk (1:I)) w
  have hb : Null b := by
    have e := he.pull (show Continuous (Prod.mk (1:I) : K.carrier → _) by fun_prop)
    rw [pull_sub] at e
    exact e.finish (h _ (.inr rfl))
  refine ⟨w - ramp b,?_,?_⟩
  · rw [sub_right_comm]
    exact he.sub (fun p => (hb p.2).ramp p.1)
  · rintro t (rfl|rfl)
    · rw [pull_sub,hz,ramp_zero (hb K.pt).nil,sub_zero]
    · rw [pull_sub,ramp_one]; exact sub_self _

end Barratt.AS.Cone

end

/-! Vanishing in the two-cell gap. This uses only the cochains
on the sphere and the two explicit coordinate maps on the cone. -/
noncomputable section
namespace Barratt.AS.Cone
open Filter Set Topology CubeMap
open scoped unitInterval

variable {K L : Based} {a : K.Map L} {R : Type} [Ring R] {n : ℕ}

theorem polar_germ {v : Co (I × K.carrier) R}
    (h : ∀ t : I, t = 0 ∨ t = 1 → pull (Prod.mk t) v = 0)
    {x : Quot (Rel a)} (hx : height (data a) x = 0 ∨ height (data a) x = 1) :
    Germ x (pull (polar a) v) := by
  let t := height (data a) x
  have he : Null (pull (Prod.mk t ∘ angular (data a)) v) := by
    rw [← pull_pull,h _ hx,pull_zero]; exact Null.zero
  apply (he x).local_pull
  filter_upwards [((height (data a)).continuous.tendsto x).eventually
    (expand_near _ hx)] with y hy
  exact Prod.ext hy rfl

variable {u : Co (Quot (Rel a)) R}

theorem flat_germ (hg : Germ (tip a) u) (hb : Null (pull (base a).f u))
    {x : Quot (Rel a)} (hx : height (data a) x = 0 ∨ height (data a) x = 1) :
    Germ x (pull (flat a) u) := by
  rcases hx with h|h
  · have hn : height (data a) x ≠ 1 := by rw [h]; exact zero_ne_one
    have e := Germ.pull (f := retract (data a)) (hb _) (retract_cont _ hn)
    rw [pull_pull] at e
    apply e.local_pull
    have hl : (height (data a) x : ℝ) < 1/4 := by rw [h]; norm_num
    filter_upwards [(isOpen_lt (height_cont (data a)) continuous_const).mem_nhds hl] with y hy
    exact flat_low _ _ (le_of_lt hy)
  · apply (Null.const hg x).local_pull
    have hl : 3/4 < (height (data a) x : ℝ) := by rw [h]; norm_num
    filter_upwards [(isOpen_lt continuous_const (height_cont (data a))).mem_nhds hl] with y hy
    exact flat_high _ _ (le_of_lt hy)

theorem flat_primitive {v : Co (I × K.carrier) R}
    (hg : Germ (tip a) u) (hb : Null (pull (base a).f u))
    (hv : Null (pull (top (Rel a)) u - d v))
    (h : ∀ t : I, t = 0 ∨ t = 1 → pull (Prod.mk t) v = 0) : Exact (pull (flat a) u) := by
  refine ⟨pull (polar a) v,fun x => ?_⟩
  by_cases hx : height (data a) x = 0 ∨ height (data a) x = 1
  · exact (flat_germ hg hb hx).sub (polar_germ h hx).d
  obtain ⟨h₀,h₁⟩ := not_or.mp hx
  have hc : ContinuousAt (polar a) x :=
    (expandEnd.continuous.comp (height (data a)).continuous).continuousAt.prodMk_nhds
      (angular_cont _ h₀ h₁)
  have he := Germ.pull (f := polar a) (hv _) hc
  rw [pull_sub,pull_pull,← d_pull] at he
  have ha : Germ x (pull (flat a) u - pull (top (Rel a) ∘ polar a) u) := by
    refine ⟨{z | height (data a) z ≠ 0},
      (isOpen_ne_fun (height (data a)).continuous continuous_const).mem_nhds h₀,?_⟩
    intro l hl
    have eq : l.map (flat a) = l.map (top (Rel a) ∘ polar a) :=
      List.map_congr_left fun y hy => flat_at a y (hl y hy)
    rw [Pi.sub_apply,pull_apply,pull_apply,eq,sub_self]
  simpa only [sub_add_sub_cancel] using ha.add he

variable [CompactSpace K.carrier] [CompactSpace L.carrier]

theorem exact_over (hu : Closed u) (hl : Len (n+3) u) (he : Exact (pull (base a).f u))
    (hk : Vanishes K.carrier R (n+1)) : Exact u := by
  obtain ⟨v,hv,lv,hg,hb,hd⟩ := reduce_bottom hu hl he
  have h₀ : Null (pull (endAt K 0) (pull (top (Rel a)) v)) := by
    rw [pull_pull,show top (Rel a) ∘ endAt K 0 = (base a).f ∘ a.f from funext (top_start a),
      ← pull_pull]; exact hb.pull a.f.continuous
  have h₁ : Null (pull (endAt K 1) (pull (top (Rel a)) v)) := by
    rw [pull_pull,show top (Rel a) ∘ endAt K 1 = fun _ => tip a from funext (top_end a)]
    exact Null.const hg
  obtain ⟨w,ew,hw⟩ := periphery (cylinder hv) (lv.pull _) h₀ h₁ hk
  obtain ⟨z,ez,hz⟩ := straight hw
  have e := ez.d
  rw [d_sub] at e
  have hy := ew.sub e
  rw [sub_sub_sub_cancel_right] at hy
  have hf := (hv.homotopy_iff (flat_homotopic a)).mp (flat_primitive hg hb hy hz)
  change Exact (pull id v) at hf
  rw [pull_id] at hf
  exact hd.iff_of_sub.mpr hf

theorem vanish (a : K.Map L) (hl : Vanishes L.carrier R (n+2)) (hk : Vanishes K.carrier R (n+1)) :
    Vanishes (model a).carrier R (n+2) :=
  fun _ hu hc => exact_over hc hu (hl _ (hu.pull _) (hc.pull (base a).f.continuous)) hk

theorem over_vanish {N : Type} [Fintype N] [Nonempty N] [DecidableEq N]
    (i : N) (k : ℕ) (R : Type) [Ring R] {s : ℕ} (size : Fintype.card N = s+1)
    (lt : n+2 ≤ s) : Vanishes (Over i k).carrier R (n+2) := by
  letI := sphere_compact N
  exact vanish _ (cube_vanish N R _ size lt) (cube_vanish N R _ size (by omega))

end Barratt.AS.Cone

end
