import Barratt.Hit.Finite
import Barratt.AS.Letters

section

/-! Interpretation of the finite sum in an arbitrary abelian group. -/
namespace Barratt.Hit.FiniteWord
variable {G : Type} [CommGroup G] (f : Key → G)

theorem eval_flat (w : List Entry) (p : Entry → Poly) :
    eval f (w.flatMap p) = (w.map fun x => eval f (p x)).prod := by
  induction w with
  | nil => simp [eval]
  | cons a w ih =>
    rw [List.flatMap_cons,List.map_cons,List.prod_cons,← ih]
    simp [eval]

theorem eval_stage (w : List Entry) (p : Entry → Poly) (h : Prop) [Decidable h] :
    eval f (if h then w.flatMap p else []) =
      (w.map fun x => if h then eval f (p x) else 1).prod := by
  by_cases hh : h
  · simp only [if_pos hh,eval_flat]
  · simp [hh,eval]

def value (a b c d : Entry) : G :=
  if valid a b c d then f (key a b c d) ^ (term a b c d).2 else 1

theorem eval_terms (w : List Entry) :
    eval f (terms w) =
    (w.map fun a => (w.map fun b => (w.map fun c =>
      (w.map fun d => value f a b c d).prod).prod).prod).prod := by
  rw [terms,eval_flat]
  refine congrArg List.prod (List.map_congr_left ?_)
  intro a _
  rw [eval_stage]
  refine congrArg List.prod (List.map_congr_left ?_)
  intro b _
  by_cases ha : ok₁ a
  · rw [if_pos ha,eval_stage]
    refine congrArg List.prod (List.map_congr_left ?_)
    intro c _
    by_cases hb : ok₂ a b
    · rw [if_pos hb,eval_stage]
      refine congrArg List.prod (List.map_congr_left ?_)
      intro d _
      by_cases hc : ok₃ a b c
      · by_cases hd : ok₄ a b c d <;> simp [value,valid,ha,hb,hc,hd,eval,term]
      · simp [hc,value,valid]
    · simp [hb,value,valid]
  · simp [ha,value,valid]

end Barratt.Hit.FiniteWord

end

/-! Only strictly descending traversal indices and pairwise distinct
input letters can give a nonconstant block. The pinch forces the
latest letter to have been the first input. -/
noncomputable section
namespace Barratt.Hit
open Actual CubeMap FiniteWord
open scoped unitInterval

def zones (a : Ix → Occ) : Grid := fun i => (a i).zone
def ids (a : Ix → Occ) : Ix → Ix := fun i => (a i).mark.id
def signs (a : Ix → Occ) : Ix → Bool := fun i => (a i).mark.rev

theorem seen_block (a : Ix → Occ) (x : Params) (t : Times) :
    seen (rawMixed x) (warp (zones a) t) =
      point (ids a) x (fun i => direct (signs a i) (t i)) := by
  funext i
  exact congrArg (Bands.view i).f (((a i).fit x (t i)).trans ((a i).mark.apply _ _))

theorem four_vec (a b c d : Occ) : four a b c d = zones (vec a b c d) := by
  funext i; fin_cases i <;> rfl

theorem strict_time {p : Loop} {u : Times} (h : read p u ≠ Target.pt) :
    ordered u ∧ join (seen p u) ≠ Target.pt ∧
      ∀ i j, i ≠ j → u i ≠ u j := by
  unfold read at h
  split at h
  · exact ⟨‹_›,h,fun i j he e => h (collide p u i j he e)⟩
  · exact False.elim (h rfl)

theorem strict_rank {a : Ix → Occ} (ha : ∀ i, a i ∈ allOcc) {t : Times}
    (hi : Function.Injective (ids a)) (i j : Ix) (he : i ≠ j)
    (ht : warp (zones a) t i < warp (zones a) t j) :
    (a i).num < (a j).num := by
  rcases lt_trichotomy (a i).num (a j).num with h|h|h
  · exact h
  · have eq := same (ha i) (ha j) h
    exact False.elim (he (hi (congrArg (fun z : Occ => z.mark.id) eq)))
  · exact False.elim ((not_le.mpr ht) (before (ha j) (ha i) h (t j) (t i)))

theorem must_be_valid {a : Ix → Occ} (ha : ∀ i, a i ∈ allOcc) {t : Times} {x : Params}
    (h : val (small (zones a)) t x ≠ Target.pt) :
    valid (a 0).label (a 1).label (a 2).label (a 3).label := by
  rw [small_val] at h
  obtain ⟨⟨h₁,h₂,h₃⟩,hp,hn⟩ := strict_time h
  rw [seen_block] at hp
  obtain ⟨hz,hi⟩ := point_conditions hp
  have n₁ := strict_rank ha (t := t) hi 1 0 (by decide)
    (lt_of_le_of_ne h₁ (hn _ _ (by decide)))
  have n₂ := strict_rank ha (t := t) hi 2 1 (by decide)
    (lt_of_le_of_ne h₂ (hn _ _ (by decide)))
  have n₃ := strict_rank ha (t := t) hi 3 2 (by decide)
    (lt_of_le_of_ne h₃ (hn _ _ (by decide)))
  have ne (i j : Ix) (h : i ≠ j) : (a i).mark.id ≠ (a j).mark.id :=
    fun e => h (hi e)
  exact ⟨hz,⟨n₁,ne 0 1 (by decide)⟩,⟨n₂,ne 0 2 (by decide),ne 1 2 (by decide)⟩,
    ⟨n₃,ne 0 3 (by decide),ne 1 3 (by decide),ne 2 3 (by decide)⟩⟩

theorem valid_block {a : Ix → Occ} (ha : ∀ i, a i ∈ allOcc)
    (h : valid (a 0).label (a 1).label (a 2).label (a 3).label) :
    small (zones a) = oriented (ids a) (signs a) := by
  apply val_ext
  intro t x
  have ho : ordered (warp (zones a) t) :=
    ⟨before (ha 1) (ha 0) h.2.1.1 (t 1) (t 0),
     before (ha 2) (ha 1) h.2.2.1.1 (t 2) (t 1),
     before (ha 3) (ha 2) h.2.2.2.1 (t 3) (t 2)⟩
  rw [small_val,read,if_pos ho,seen_block,oriented_val]

def evaluate (k : Key) : Score := cl (plain (vec k.1 k.2.1 k.2.2.1 k.2.2.2))

theorem block_value {a b c d : Occ} (ha : a ∈ allOcc) (hb : b ∈ allOcc) (hc : c ∈ allOcc)
    (hd : d ∈ allOcc) :
    cl (block a b c d) = value evaluate a.label b.label c.label d.label := by
  let v := vec a b c d
  have hs : ∀ i, v i ∈ allOcc := by
    intro i; fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  rw [block,four_vec,value]
  split
  · rename_i h
    rw [valid_block hs h,oriented_cl]
    have e : ids v = vec a.mark.id b.mark.id c.mark.id d.mark.id := by
      funext i; fin_cases i <;> rfl
    rw [e]; rfl
  · rename_i hn
    apply val_zero
    intro t x
    exact by_contra fun h => hn (must_be_valid hs h)

end Barratt.Hit

end

/-! The quotient of the parameter product that is relevant to the
mixed bracket. Relative homotopies of the fourfold cubes descend
because the exceptional fiber is precisely the set called dead. -/
noncomputable section
namespace Barratt.Hit
open Slot Samelson Balanced CubeMap Actual Topology
open scoped unitInterval
attribute [local instance] A_compact A_t2 Y_compact Y_t2 Cofiber.topA_compact Cofiber.topA_t2

def parameter : C(Params,Cofiber.Top.carrier) := Cofiber.proj.f.comp (π₄ Y)
theorem parameter_apply (x : Params) : parameter x = pack TopA A A A (q.f x.1,x.2) := rfl
theorem parameter_onto : Function.Surjective parameter :=
  Cofiber.proj_surjective.comp (pack_surjective Y A A A)

theorem at_base (x : Params) : parameter x = Cofiber.Top.pt ↔ x ∈ dead := by
  rw [parameter_apply]
  constructor
  · intro h
    change pack TopA A A A (q.f x.1,x.2) = pack TopA A A A (TopA.pt,A.pt,A.pt,A.pt) at h
    rcases pack_eq h with z|z
    · exact .inl (congrArg Prod.fst z)
    · exact z.1
  · exact pack_base (A := TopA) (B := A) (C := A) (D := A) (q.f x.1,x.2)

theorem single {x y : Params} (h : parameter x = parameter y) (hn : parameter x ≠ Cofiber.Top.pt) :
    x = y := by
  have he := Cofiber.proj_injective_off_base (π₄ Y x) (π₄ Y y) h hn
  rcases pack_eq he with he|he
  · exact he
  · exact False.elim (hn ((congrArg Cofiber.proj.f (pack_base x he.1)).trans Cofiber.proj.base))

theorem descend_rel {V : Type} [TopologicalSpace V] {f g : C(Cofiber.Top.carrier,V)}
    (h : (f.comp parameter).HomotopicRel (g.comp parameter) dead) :
    f.HomotopicRel g {Cofiber.Top.pt} := by
  obtain ⟨H⟩ := h
  let r := Function.surjInv parameter_onto
  have hr (y) : parameter (r y) = y := Function.surjInv_eq parameter_onto y
  let F : I × Cofiber.Top.carrier → V := fun p => H (p.1,r p.2)
  have he (s : I) (x : Params) : F (s,parameter x) = H (s,x) := by
    change H (s,r (parameter x)) = _
    by_cases hn : parameter x = Cofiber.Top.pt
    · rw [H.eq_fst s ((at_base _).mp ((hr _).trans hn)),H.eq_fst s ((at_base x).mp hn)]
      simp only [ContinuousMap.comp_apply,hr]
    · rw [single (hr (parameter x)).symm hn |>.symm]
  refine ⟨{ toFun := F,continuous_toFun := ?_,map_zero_left := ?_,map_one_left := ?_,
            prop' := ?_ }⟩
  · letI : T2Space Cofiber.Top.carrier := four_t2
    have hq : IsQuotientMap (Prod.map (id : I → I) parameter) :=
      IsQuotientMap.of_surjective_continuous (Function.surjective_id.prodMap parameter_onto)
        (continuous_id.prodMap parameter.continuous)
    exact hq.continuous_iff.mpr (H.continuous.congr fun p => (he p.1 p.2).symm)
  · intro x; simp [F,hr]
  · intro x; simp [F,hr]
  · intro s x hx
    have hz : r x ∈ dead := (at_base _).mp ((hr x).trans hx)
    exact (H.eq_fst s hz).trans (congrArg f (hr x))

def onTop := Based.thenMap (Relative.bracket assembly) test

theorem onTop_apply (x : Params) :
    onTop.f (parameter x) = testLoop (FourFaces.normalize Collar.mixed rawMixed x) := by
  change test.f ((Relative.bracket assembly).f (Cofiber.proj.f (π₄ Y x))) = _
  rw [Relative.bracket,Cofiber.factor_proj]
  change testLoop (L'.f (π₄ Y x)) = _
  rw [mixed_pack]

theorem onTop_rel {g : Cofiber.Top.Map Output} {k : Box}
    (h : cl actualBox = cl k) (hg : ∀ x t, g.f (parameter x) t = val k t x) :
    onTop.f.HomotopicRel g.f {Cofiber.Top.pt} := by
  apply descend_rel
  have e : onTop.f.comp parameter = testLoop.comp (FourFaces.normalize Collar.mixed rawMixed) :=
    ContinuousMap.ext onTop_apply
  have d : g.f.comp parameter = back k :=
    ContinuousMap.ext fun x => GenLoop.ext _ _ fun t => hg x t
  rw [e,d]
  exact back_normalized.trans (back_equal h)

end Barratt.Hit

end

/-! The calculation on actual paths. All signs are retained.
After disjoint-band evaluation the mixed Samelson map is, up to
relative homotopy, the reversal of a single product of meridians. -/
noncomputable section
namespace Barratt.Hit
open CubeMap FiniteWord
open scoped unitInterval

theorem from_blocks : cl actualBox = eval evaluate (terms (Tree.word.enumerate 0)) := by
  rw [all_blocks,eval_terms,← all_labels]
  simp only [List.map_map,Function.comp_def]
  refine congrArg List.prod (List.map_congr_left ?_)
  intro a ha
  refine congrArg List.prod (List.map_congr_left ?_)
  intro b hb
  refine congrArg List.prod (List.map_congr_left ?_)
  intro c hc
  refine congrArg List.prod (List.map_congr_left ?_)
  intro d hd
  exact block_value ha hb hc hd

theorem word_formula : cl actualBox = (cl (plain id))⁻¹ := by
  rw [from_blocks,total]
  have e : vec 0 1 2 3 = (id : Ix → Ix) := by funext i; fin_cases i <;> rfl
  change (cl (plain (vec 0 1 2 3)))⁻¹ = _
  rw [e]

def mainBox := invert 0 true (plain id)

theorem main_formula : cl actualBox = cl mainBox := by
  rw [mainBox,invert_cl,word_formula]
  simp [wt]

theorem main_apply (x : Params) (t : Times) :
    val mainBox t x = join (point id x (reverseAt 0 true t)) := by
  rw [mainBox,invert_val,plain_val]

theorem word_homotopy (g : Cofiber.Top.Map Output)
    (h : ∀ x t, g.f (parameter x) t = join (point id x (reverseAt 0 true t))) :
    onTop.f.HomotopicRel g.f {Cofiber.Top.pt} :=
  onTop_rel main_formula (fun x t => (h x t).trans (main_apply _ _).symm)

end Barratt.Hit

end

/-! Removing the suspension bands after the single surviving product
has been isolated. This step is valid on the fourfold smash itself. -/
noncomputable section
namespace Barratt.Hit
open Slot Samelson Balanced Bands CubeMap
open scoped unitInterval
attribute [local instance] A_compact A_t2 Y_compact Y_t2 Cofiber.topA_compact Cofiber.topA_t2

abbrev Root := Four TopA Y Y Y
abbrev Inputs := Prod4 TopA A A A
abbrev Outputs := Prod4 TopA Y Y Y
abbrev S := I × Times

def path₀ : Barratt.Family S TopA Q where
  f := ⟨fun z => TopA.meridian
    (reverseAt 0 true z.1.2 0,(band Ztop 0 z.1.1).f z.2),by
      simp only [reverseAt,↓reduceIte,direct]
      fun_prop⟩
  base t := TopA.meridian_base _ _ (.inr (.inr (band Ztop 0 _).base))

def pathAt (i : Ix) : Barratt.Family S A X where
  f := ⟨fun z => Y.meridian (z.1.2 i,(band Z i z.1.1).f (inc.f z.2)),by fun_prop⟩
  base t := Y.meridian_base _ _ (.inr (.inr
    ((congrArg (band Z i t.1).f inc.base).trans (band Z i _).base)))

def product : Barratt.Family S Cofiber.Top Target :=
  (path₀.smash (pathAt 2)).smash ((pathAt 1).smash (pathAt 3))

theorem product_apply (s : I) (t : Times) (x : Inputs) :
    product.f ((s,t),pack TopA A A A x) =
    pack Q X X X (TopA.meridian (unitInterval.symm (t 0),(band Ztop 0 s).f x.1),
      Y.meridian (t 1,(band Z 1 s).f (inc.f x.2.1)),
      Y.meridian (t 2,(band Z 2 s).f (inc.f x.2.2.1)),
      Y.meridian (t 3,(band Z 3 s).f (inc.f x.2.2.2))) := rfl

theorem product_end (s : I) (t : Times) (h : t ∈ Cube.boundary Ix)
    (x : Cofiber.Top.carrier) : product.f ((s,t),x) = Target.pt := by
  obtain ⟨z,rfl⟩ := pack_surjective TopA A A A x
  rw [product_apply]
  apply pack_base
  obtain ⟨i,hi⟩ := h
  fin_cases i
  · left
    apply TopA.meridian_base
    change t 0 = 0 ∨ t 0 = 1 at hi
    rcases hi with h|h <;> simp [h]
  · exact .inr (.inl (Y.meridian_base _ _ (hi.imp_right Or.inl)))
  · exact .inr (.inr (.inl (Y.meridian_base _ _ (hi.imp_right Or.inl))))
  · exact .inr (.inr (.inr (Y.meridian_base _ _ (hi.imp_right Or.inl))))

def canonical (s : I) : Cofiber.Top.Map Output where
  f := ⟨fun x => ⟨⟨fun t => product.f ((s,t),x),by fun_prop⟩,fun t ht => product_end s t ht x⟩,by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : Cofiber.Top.carrier × Times => product.f ((s,z.2),z.1))
    fun_prop⟩
  base := GenLoop.ext _ _ fun t => product.base _

theorem at_one (x : Params) (t : Times) :
    (canonical 1).f (parameter x) t = join (point id x (reverseAt 0 true t)) := by
  rw [parameter_apply]
  change product.f ((1,t),pack TopA A A A (q.f x.1,x.2)) = _
  rw [product_apply,← q_band]
  rfl

theorem remove : (canonical 0).f.HomotopicRel (canonical 1).f {Cofiber.Top.pt} := by
  refine ⟨{ toFun := fun p => (canonical p.1).f p.2
            continuous_toFun := ?_
            map_zero_left := fun _ => rfl
            map_one_left := fun _ => rfl
            prop' := ?_ }⟩
  · apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : (I × Cofiber.Top.carrier) × Times => product.f ((z.1.1,z.2),z.1.2))
    fun_prop
  · rintro s x (h : x = Cofiber.Top.pt)
    subst x
    exact (canonical s).base.trans (canonical 0).base.symm

theorem canonical_rel : onTop.f.HomotopicRel (canonical 0).f {Cofiber.Top.pt} :=
  (word_homotopy _ at_one).trans remove.symm

def into : Cofiber.Top.Map Root :=
  CellMap.product (Based.smashLeft TopA inc) (CellMap.product inc inc)

theorem into_pack (x : Inputs) :
    into.f (pack TopA A A A x) =
    pack TopA Y Y Y (x.1,inc.f x.2.1,inc.f x.2.2.1,inc.f x.2.2.2) := rfl

def undo (t : Times) := reverseAt 0 true t

@[fun_prop] theorem continuous_undo : Continuous undo := by
  apply continuous_pi
  intro i
  change Continuous (fun t : Times => if i = 0 then direct true (t 0) else t i)
  by_cases h : i = 0 <;> simp only [h,↓reduceIte,direct] <;> fun_prop

theorem undo_end (t : Times) (ht : t ∈ Cube.boundary Ix) : undo t ∈ Cube.boundary Ix := by
  obtain ⟨i,hi⟩ := ht
  refine ⟨i,?_⟩
  by_cases h : i = 0
  · subst i
    rcases hi with h|h <;> simp [undo,reverseAt,direct,h]
  · simpa only [undo,reverseAt,h,↓reduceIte] using hi

def meridians : C(Times × Outputs,Target.carrier) :=
  ⟨fun z => pack Q X X X
    (TopA.meridian (z.1 0,z.2.1),Y.meridian (z.1 1,z.2.2.1),
      Y.meridian (z.1 2,z.2.2.2.1),Y.meridian (z.1 3,z.2.2.2.2)),by fun_prop⟩

theorem canonical_pack (t : Times) (x : Inputs) :
    (canonical 0).f (pack TopA A A A x) (undo t) =
      meridians (t,x.1,inc.f x.2.1,inc.f x.2.2.1,inc.f x.2.2.2) := by
  change product.f ((0,undo t),pack TopA A A A x) = _
  rw [product_apply,start,start,start,start]
  have e : unitInterval.symm (undo t 0) = t 0 := by simp [undo,reverseAt,direct]
  rw [e]
  rfl

end Barratt.Hit

end
