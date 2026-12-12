import Barratt.AS.Force

/-! Gathering the four meridian times as the four outer suspension
coordinates. This is constructed on the actual smash quotient. -/
noncomputable section
namespace Barratt.Hit
open Slot Samelson Balanced CubeMap Topology

attribute [local instance] Y_compact Y_t2 X_compact X_t2 Cofiber.topA_compact Cofiber.topA_t2

theorem meridians_onto : Function.Surjective meridians := by
  intro z
  obtain ⟨⟨a,b,c,d⟩,rfl⟩ := pack_surjective Q X X X z
  obtain ⟨⟨i,u⟩,rfl⟩ := (AS.sus_collapse TopA).onto a
  obtain ⟨⟨j,v⟩,rfl⟩ := (AS.sus_collapse Y).onto b
  obtain ⟨⟨k,w⟩,rfl⟩ := (AS.sus_collapse Y).onto c
  obtain ⟨⟨l,y⟩,rfl⟩ := (AS.sus_collapse Y).onto d
  exact ⟨(vec i j k l,u,v,w,y),rfl⟩

def spread (z : Times × Outputs) : Prod4 Q X X X :=
  (TopA.meridian (z.1 0,z.2.1),Y.meridian (z.1 1,z.2.2.1),
    Y.meridian (z.1 2,z.2.2.2.1),Y.meridian (z.1 3,z.2.2.2.2))

theorem meridians_inj (z w : Times × Outputs) (e : meridians z = meridians w)
    (h : meridians z ≠ Target.pt) : z = w := by
  have hn : ¬ wedge (spread z) := fun hw => h (pack_base _ hw)
  have he : spread z = spread w :=
    (pack_eq (p := spread z) (q := spread w) e).resolve_right (fun k => hn k.1)
  have a := (AS.sus_collapse TopA).off (z.1 0,z.2.1) (w.1 0,w.2.1)
    (congrArg Prod.fst he)
  have b := (AS.sus_collapse Y).off (z.1 1,z.2.2.1) (w.1 1,w.2.2.1)
    (congrArg (fun p => p.2.1) he)
  have c := (AS.sus_collapse Y).off (z.1 2,z.2.2.2.1) (w.1 2,w.2.2.2.1)
    (congrArg (fun p => p.2.2.1) he)
  have d := (AS.sus_collapse Y).off (z.1 3,z.2.2.2.2) (w.1 3,w.2.2.2.2)
    (congrArg (fun p => p.2.2.2) he)
  have h₀ := a.resolve_left (fun k => hn (.inl k))
  have h₁ := b.resolve_left (fun k => hn (.inr (.inl k)))
  have h₂ := c.resolve_left (fun k => hn (.inr (.inr (.inl k))))
  have h₃ := d.resolve_left (fun k => hn (.inr (.inr (.inr k))))
  refine Prod.ext ?_ (Prod.ext ((Prod.mk.inj h₀).2) (Prod.ext ((Prod.mk.inj h₁).2)
    (Prod.ext ((Prod.mk.inj h₂).2) ((Prod.mk.inj h₃).2))))
  funext i
  fin_cases i
  · exact (Prod.mk.inj h₀).1
  · exact (Prod.mk.inj h₁).1
  · exact (Prod.mk.inj h₂).1
  · exact (Prod.mk.inj h₃).1

def gather : C(Times × Outputs,(Root.susp 4).carrier) :=
  ⟨fun z => suspended Root 4 (z.1,pack TopA Y Y Y z.2),by fun_prop⟩

theorem gather_base (z : Times × Outputs) (h : meridians z = Target.pt) :
    gather z = (Root.susp 4).pt := by
  have he : wedge (spread z) := by
    change pack Q X X X (spread z) = pack Q X X X (Q.pt,X.pt,X.pt,X.pt) at h
    rcases pack_eq h with a|a
    · exact .inl (congrArg Prod.fst a)
    · exact a.1
  have hf : z.1 ∈ Cube.boundary Ix ∨ wedge z.2 := by
    rcases he with e|e|e|e
    · rcases (TopA.meridian_eq_base_iff (z.1 0) z.2.1).mp e with e|e|e
      · exact .inl ⟨0,.inl e⟩
      · exact .inl ⟨0,.inr e⟩
      · exact .inr (.inl e)
    · rcases (Y.meridian_eq_base_iff (z.1 1) z.2.2.1).mp e with e|e|e
      · exact .inl ⟨1,.inl e⟩
      · exact .inl ⟨1,.inr e⟩
      · exact .inr (.inr (.inl e))
    · rcases (Y.meridian_eq_base_iff (z.1 2) z.2.2.2.1).mp e with e|e|e
      · exact .inl ⟨2,.inl e⟩
      · exact .inl ⟨2,.inr e⟩
      · exact .inr (.inr (.inr (.inl e)))
    · rcases (Y.meridian_eq_base_iff (z.1 3) z.2.2.2.2).mp e with e|e|e
      · exact .inl ⟨3,.inl e⟩
      · exact .inl ⟨3,.inr e⟩
      · exact .inr (.inr (.inr (.inr e)))
  change suspended Root 4 (z.1,pack TopA Y Y Y z.2) = _
  rcases hf with ht|hw
  · exact suspended_boundary _ _ _ ht _
  · rw [pack_base _ hw]; exact suspended_base _ _ _

private def pick := Function.surjInv meridians_onto
private theorem choose (z : Target.carrier) : meridians (pick z) = z :=
  Function.surjInv_eq meridians_onto z

theorem gather_pick (z : Times × Outputs) : gather (pick (meridians z)) = gather z := by
  by_cases h : meridians z = Target.pt
  · rw [gather_base z h,gather_base _ ((choose _).trans h)]
  · exact congrArg gather (meridians_inj _ _ (choose _).symm h).symm

def shift : Target.Map (Root.susp 4) where
  f := ⟨gather ∘ pick,by
    letI : CompactSpace Q.carrier := TopA.sus_compact
    letI : T2Space Q.carrier := TopA.sus_t2
    letI : T2Space Target.carrier := four_t2
    have hq := IsQuotientMap.of_surjective_continuous meridians_onto meridians.continuous
    exact hq.continuous_iff.mpr (gather.continuous.congr fun z => (gather_pick z).symm)⟩
  base := gather_base _ (choose _)

theorem shift_apply (z : Cofiber.Top.carrier) (t : Times) :
    shift.f ((canonical 0).f z (undo t)) = suspended Root 4 (t,into.f z) := by
  obtain ⟨x,rfl⟩ := pack_surjective TopA A A A z
  rw [canonical_pack,into_pack]
  exact gather_pick _

end Barratt.Hit

end

/-! Evaluation in four extra cubical coordinates gives an honest group
homomorphism. Its composite with the mixed bracket is suspension of
the inclusion into the three remaining Y factors. -/
noncomputable section
namespace Barratt.Hit
open Slot CubeMap Function
open scoped unitInterval

variable {N : Type}

def scan (g : Rep N Output) : Rep (Ix ⊕ N) (Root.susp 4) := by
  refine ⟨⟨fun z => shift.f (g (z ∘ Sum.inr) (undo (z ∘ Sum.inl))),?_⟩,?_⟩
  · have hl : Continuous (fun z : Ix ⊕ N → I => z ∘ Sum.inl) :=
      continuous_pi fun _ => continuous_apply _
    have hr : Continuous (fun z : Ix ⊕ N → I => z ∘ Sum.inr) :=
      continuous_pi fun _ => continuous_apply _
    exact shift.f.continuous.comp (((continuous_subtype_val.comp
      (g.val.continuous.comp hr))).eval (continuous_undo.comp hl))
  · intro z hz
    change shift.f (g (z ∘ Sum.inr) (undo (z ∘ Sum.inl))) = _
    rcases Cube.boundary_sum_iff.mp hz with h|h
    · exact (congrArg shift.f ((g (z ∘ Sum.inr)).property _ (undo_end _ h))).trans shift.base
    · rw [GenLoop.boundary g _ h]
      exact shift.base

theorem scan_apply (g : Rep N Output) (z : Ix ⊕ N → I) :
    scan g z = shift.f (g (z ∘ Sum.inr) (undo (z ∘ Sum.inl))) := rfl

theorem scan_eq {g h : Rep N Output} (e : GenLoop.Homotopic g h) :
    GenLoop.Homotopic (scan g) (scan h) := by
  obtain ⟨H⟩ := e
  have hl : Continuous (fun z : I × (Ix ⊕ N → I) => z.2 ∘ Sum.inl) :=
    continuous_pi fun _ => (continuous_apply _).comp continuous_snd
  have hr : Continuous (fun z : I × (Ix ⊕ N → I) => z.2 ∘ Sum.inr) :=
    continuous_pi fun _ => (continuous_apply _).comp continuous_snd
  refine ⟨{ toFun := fun p => shift.f (H (p.1,p.2 ∘ Sum.inr) (undo (p.2 ∘ Sum.inl)))
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · exact shift.f.continuous.comp ((continuous_subtype_val.comp
      (H.continuous.comp (continuous_fst.prodMk hr))).eval (continuous_undo.comp hl))
  · intro z; rw [H.apply_zero]; rfl
  · intro z; rw [H.apply_one]; rfl
  · intro s z hz
    apply Eq.trans _ ((scan g).property z hz).symm
    change shift.f (H (s,z ∘ Sum.inr) (undo (z ∘ Sum.inl))) = _
    rcases Cube.boundary_sum_iff.mp hz with a|a
    · exact (congrArg shift.f ((H (s,z ∘ Sum.inr)).property _ (undo_end _ a))).trans shift.base
    · rw [H.eq_fst s a,g.property _ a]
      exact shift.base

variable [DecidableEq N]

theorem scan_trans (g h : Rep N Output) (i : N) :
    scan (GenLoop.transAt i g h) = GenLoop.transAt (.inr i) (scan g) (scan h) := by
  apply GenLoop.ext
  intro t
  have l (s : I) : update t (.inr i) s ∘ Sum.inl = t ∘ Sum.inl := by
    funext j; simp
  have r (s : I) : update t (.inr i) s ∘ Sum.inr = update (t ∘ Sum.inr) i s := by
    funext j; by_cases e : j = i <;> simp [e]
  simp only [scan_apply,GenLoop.transAt,GenLoop.coe_copy,l,r,comp_apply]
  split <;> rfl

variable [Nonempty N]

def cubeHom {M : Type} [DecidableEq M] [Nonempty M] {D E : Based}
    (f : Rep N D → Rep M E) (i : N) (j : M)
    (he : ∀ {g h}, GenLoop.Homotopic g h → GenLoop.Homotopic (f g) (f h))
    (hf : f GenLoop.const = GenLoop.const)
    (hm : ∀ g h, f (GenLoop.transAt i g h) = GenLoop.transAt j (f g) (f h)) :
    HomotopyGroup N D.carrier D.pt →* HomotopyGroup M E.carrier E.pt where
  toFun := Quotient.map f (fun _ _ h => he h)
  map_one' := congrArg cl hf
  map_mul' := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro g h
    let F : HomotopyGroup N D.carrier D.pt → HomotopyGroup M E.carrier E.pt :=
      Quotient.map f (fun _ _ h => he h)
    refine (congrArg F (HomotopyGroup.mul_spec (i := i) (p := g) (q := h))).trans ?_
    exact (congrArg cl (hm h g)).trans
      (HomotopyGroup.mul_spec (i := j) (p := f g) (q := f h)).symm

def scanHom (N : Type) [DecidableEq N] [Nonempty N] :
    HomotopyGroup N Output.carrier Output.pt →*
    HomotopyGroup (Ix ⊕ N) (Root.susp 4).carrier (Root.susp 4).pt :=
  let i := Classical.arbitrary N
  cubeHom (D := Output) (E := Root.susp 4) scan i (Sum.inr i) (fun h => scan_eq h)
    (GenLoop.ext _ _ fun _ => shift.base) (fun g h => scan_trans g h i)

omit [DecidableEq N] [Nonempty N] in
theorem post_rel {D E : Based} {f g : D.Map E} (h : f.f.HomotopicRel g.f {D.pt})
    (k : Rep N D) : cl (post f k) = cl (post g k) := by
  obtain ⟨H⟩ := h
  apply Quotient.sound
  refine ⟨{ toFun := fun p => H (p.1,k p.2)
            continuous_toFun := by fun_prop
            map_zero_left := fun x => H.apply_zero _
            map_one_left := fun x => H.apply_one _
            prop' := fun t x hx => H.eq_fst t (show k x ∈ ({D.pt} : Set _) from k.property x hx) }⟩

omit [DecidableEq N] [Nonempty N] in
theorem scan_canonical (k : Rep N Cofiber.Top) :
    scan (post (canonical 0) k) = Chart.susp 4 (post into k) :=
  GenLoop.ext _ _ fun z => shift_apply (k (z ∘ Sum.inr)) (z ∘ Sum.inl)

theorem scan_onTop (k : Rep N Cofiber.Top) :
    scanHom N (induced N onTop (cl k)) = cl (Chart.susp 4 (post into k)) := by
  rw [induced_cl,post_rel canonical_rel,← scan_canonical]
  rfl

end Barratt.Hit

end

/-! A direct ordered-evaluation detector on π₁₀₂(X). The comparison
comes from the actual loop representatives and holds for every first
filling. No comparison theorem for James spaces is used. -/
noncomputable section
namespace Barratt.Hit
open CubeMap Sphere Actual AS
attribute [local instance] based_nonempty top_compact top_t2 Y_compact Y_t2
  Based.smash_compact Based.smash_t2

abbrev N := Ix ⊕ I101
abbrev Goal := Root.susp 4
abbrev Group105 := HomotopyGroup N Goal.carrier Goal.pt

def detect : Pi102 →* Group105 :=
  (scanHom I101).comp ((induced I101 test).comp Relative.project)

def suspendedTop : Rep N Goal := Chart.susp 4 (post into Relative.top)

theorem detect_formula (l : construction.Filling) :
    detect (construction.x l) = (cl suspendedTop)⁻¹ := by
  change scanHom I101 (induced I101 test
    (Relative.project (assembly.construction.x l))) = _
  rw [Relative.cut_formula,map_inv,map_inv]
  change (scanHom I101 (induced I101 onTop (cl Relative.top)))⁻¹ = _
  rw [scan_onTop]
  rfl

variable {R : Type} [Ring R]

def sensor (l : Letters R) : Red Goal R 105 := (ambient l).susp 4

theorem signal (l : Letters R) : Strong (pull (descend suspendedTop).f (sensor l).co) :=
  strong_susp (post into Relative.top) (ambient l) (ambient_strong l) 4

theorem detected (l : Letters R) (k : construction.Filling) :
    visible (sensor l) (detect (construction.x k))⁻¹ := by
  rw [detect_formula,inv_inv,visible_cl]
  exact (signal l).nonzero

theorem relative_nonzero (k : construction.Filling) :
    Relative.project (construction.x k) ≠ 1 := by
  intro h
  have he := visible_ne_one (detected Letters.mod2 k)
  apply he
  change (scanHom I101 (induced I101 test (Relative.project (construction.x k))))⁻¹ = _
  rw [h,map_one,map_one,inv_one]

theorem sphere_nonzero (k : construction.Filling) : construction.x k ≠ 1 :=
  fun h => relative_nonzero k (by rw [h,map_one])

end Barratt.Hit

namespace Barratt.Actual

theorem x_ne_one : x ≠ 1 := Hit.sphere_nonzero filling

theorem in_kernel_nontrivial :
    ∃ z : Pi102, pinchStar z = 1 ∧ z ≠ 1 := ⟨x,projected,x_ne_one⟩

end Barratt.Actual

end

/-! Any integer killing the constructed class is divisible by four.
This is the limit of the direct primary test with the present letters. -/
noncomputable section
namespace Barratt.Hit
open AS Sphere CubeMap Actual

theorem goal_t2 : T2Space Goal.carrier := by
  letI := Y_compact
  letI := Y_t2
  letI := top_compact
  letI := top_t2
  letI : CompactSpace Root.carrier := by
    letI := TopA.smash_compact Y
    letI := Y.smash_compact Y
    exact (TopA.smash Y).smash_compact _
  letI : T2Space Root.carrier := Balanced.four_t2
  exact Root.susp_t2 4

attribute [local instance] goal_t2

theorem detect_divides (k : construction.Filling) (n : ℕ)
    (h : detect (construction.x k) ^ n = 1) : 4 ∣ n := by
  rw [detect_formula,inv_pow,inv_eq_one] at h
  exact order_divisible (sensor Letters.mod4) suspendedTop (signal Letters.mod4) n h

theorem relative_divides (k : construction.Filling) (n : ℕ)
    (h : Relative.project (construction.x k) ^ n = 1) : 4 ∣ n := by
  apply detect_divides k
  let f := (scanHom I101).comp (induced I101 test)
  change f (Relative.project (construction.x k)) ^ n = _
  rw [← map_pow,h,map_one]

theorem divides (k : construction.Filling) (n : ℕ) (h : construction.x k ^ n = 1) : 4 ∣ n :=
  relative_divides k n (by rw [← map_pow,h,map_one])

end Barratt.Hit

namespace Barratt.Actual

theorem four_dvd (n : ℕ) (h : x ^ n = 1) : 4 ∣ n := Hit.divides filling n h

theorem two_ne_one : x ^ 2 ≠ 1 := fun h =>
  (by decide : ¬ (4 ∣ (2:ℕ))) (four_dvd 2 h)

theorem lower_bound_four :
    ∃ z : HomotopyGroup.Pi 102 X.carrier X.pt, pinchStar z = 1 ∧ z ^ 2 ≠ 1 :=
  ⟨x,projected,two_ne_one⟩

end Barratt.Actual

end
