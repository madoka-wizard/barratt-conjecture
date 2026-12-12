import Barratt.Hit.Tracks

/-! Partial substitution by base points and convex deformations of
the four suspension coordinates. -/
noncomputable section
namespace Barratt.Hit
open Slot Samelson FourFaces
open scoped unitInterval

def cutDown (x y : Params) : Prop :=
  (x.1 = Y.pt ∨ x.1 = y.1) ∧ (x.2.1 = A.pt ∨ x.2.1 = y.2.1) ∧
  (x.2.2.1 = A.pt ∨ x.2.2.1 = y.2.2.1) ∧ (x.2.2.2 = A.pt ∨ x.2.2.2 = y.2.2.2)

theorem cutDown.refl (x : Params) : cutDown x x :=
  ⟨.inr rfl,.inr rfl,.inr rfl,.inr rfl⟩

theorem cutDown.letters {x y : Params} (h : cutDown x y) :
    ∀ i, letter x i = Y.pt ∨ letter x i = letter y i := by
  have move {a b : A.carrier} (e : a = A.pt ∨ a = b) :
      inc.f a = Y.pt ∨ inc.f a = inc.f b :=
    e.imp (fun e => (congrArg inc.f e).trans inc.base) (congrArg inc.f)
  intro i
  fin_cases i
  · exact h.1
  · exact move h.2.1
  · exact move h.2.2.1
  · exact move h.2.2.2

structure Routing (r : Params → Params) : Prop where
  maps : ∀ x ∈ dead, r x ∈ dead
  mono : ∀ {x y}, cutDown x y → cutDown (r x) (r y)

theorem route_id : Routing id := ⟨fun _ h => h,fun h => h⟩

theorem Routing.thenRoute {r s : Params → Params} (a : Routing r) (b : Routing s) :
    Routing (s ∘ r) := ⟨fun x h => b.maps _ (a.maps x h), fun h => b.mono (a.mono h)⟩

theorem cut_move {D : Based} (c : PointCollar D) {x y : D.carrier} (s : I)
    (h : x = D.pt ∨ x = y) :
    c.move (x,s) = D.pt ∨ c.move (x,s) = c.move (y,s) := by
  rcases h with rfl|rfl
  · exact .inl (c.fixed _ rfl s)
  · exact .inr rfl

theorem keep_q (x : Y.carrier) (h : q.f x = TopA.pt) (s : I) :
    q.f (Collar.mixed.move (x,s)) = TopA.pt := by
  obtain ⟨a,rfl⟩ := Cofiber.q_fiber x h
  rw [Collar.respects_inc.move,Cofiber.q_kill]

variable {e : Face Params}

theorem face_move (he : e ∈ faces Collar.mixed) (s : I) :
    Routing (fun x => e.move (x,s)) := by
  simp only [faces,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl
  · refine ⟨?_,fun h => ⟨cut_move _ s h.1,h.2⟩⟩
    intro x h
    exact Or.imp (fun z => keep_q _ z s) id h
  · refine ⟨?_,fun h => ⟨h.1,cut_move _ s h.2.1,h.2.2⟩⟩
    intro x h
    rcases h with h|h|h
    · exact .inl h
    · exact .inr (.inl ((Collar.slot.fixed _ h s).trans h))
    · exact .inr (.inr h)
  · refine ⟨?_,fun h => ⟨h.1,h.2.1,cut_move _ s h.2.2.1,h.2.2.2⟩⟩
    intro x h
    rcases h with h|h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ((Collar.slot.fixed _ h s).trans h)))
    · exact .inr (.inr (.inr h))
  · refine ⟨?_,fun h => ⟨h.1,h.2.1,h.2.2.1,cut_move _ s h.2.2.2⟩⟩
    intro x h
    rcases h with h|h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ((Collar.slot.fixed _ h s).trans h)))

theorem face_erase (he : e ∈ faces Collar.mixed) (s : I) (x : Params) :
    cutDown (e.erase x) (e.move (x,s)) := by
  simp only [faces,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl
  · exact ⟨.inl rfl,.inr rfl,.inr rfl,.inr rfl⟩
  · exact ⟨.inr rfl,.inl rfl,.inr rfl,.inr rfl⟩
  · exact ⟨.inr rfl,.inr rfl,.inl rfl,.inr rfl⟩
  · exact ⟨.inr rfl,.inr rfl,.inr rfl,.inl rfl⟩

theorem face_cut (he : e ∈ faces Collar.mixed) (x : Params) :
    cutDown (e.erase x) x := by simpa only [e.start] using face_erase he 0 x

end Barratt.Hit

end

/-! Any erased restriction of the fourfold commutator is null even in
the space of sections supported on the four input meridians. -/
noncomputable section
namespace Barratt.Hit
open Slot FourFaces LoopFam Actual
open scoped unitInterval commutatorElement

def stroke : Ix → Family
  | 0 => LoopFam.letter v (first Y)
  | 1 => LoopFam.letter incLetter (second Y)
  | 2 => LoopFam.letter incLetter (third Y)
  | 3 => LoopFam.letter incLetter (fourth Y)

theorem stroke_arc (i : Ix) (x : Params) (t : I) : stroke i x t = arc x i t := by
  fin_cases i <;> rfl

theorem raw_expr : rawMixed = left (stroke 0) (stroke 1) (stroke 2) (stroke 3) := rfl

theorem safe_raw : Safe rawMixed := raw_inside

variable {e : Face Params}

theorem safe_stroke (he : e ∈ faces Collar.mixed) (i : Ix) : Safe ((stroke i).comp e.erase) := by
  intro x t
  exact inside_mono (x := e.erase x) ⟨i,t,stroke_arc i _ _⟩ (face_cut he x).letters

theorem stroke_erased (he : e ∈ faces Collar.mixed) :
    ∃ i, (safe_stroke he i).value = 1 := by
  simp only [faces,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl
  · exact ⟨0,Safe.trivial _ (fun _ => v.base)⟩
  · exact ⟨1,Safe.trivial _ (fun _ => incLetter.base)⟩
  · exact ⟨2,Safe.trivial _ (fun _ => incLetter.base)⟩
  · exact ⟨3,Safe.trivial _ (fun _ => incLetter.base)⟩

theorem safe_erase (he : e ∈ faces Collar.mixed) : Safe (rawMixed.comp e.erase) :=
  fun x t => inside_mono (raw_inside _ t) (face_cut he x).letters

theorem erase_value (he : e ∈ faces Collar.mixed) : (safe_erase he).value = 1 := by
  suffices hh : ∀ a : Safe (rawMixed.comp e.erase), a.value = 1 from hh _
  simp only [raw_expr,LoopFam.left,comm_comp]
  intro t
  have a := safe_stroke he 0
  have b := safe_stroke he 1
  have c := safe_stroke he 2
  have d := safe_stroke he 3
  change (((a.comm b).comm c).comm d).value = 1
  rw [Safe.bracket ((a.comm b).comm c) d,Safe.bracket (a.comm b) c,Safe.bracket a b]
  obtain ⟨i,h⟩ := stroke_erased he
  fin_cases i
  · change a.value = 1 at h
    simp [h]
  · change b.value = 1 at h
    simp [h]
  · change c.value = 1 at h
    simp [h]
  · change d.value = 1 at h
    simp [h]

theorem erase_path (he : e ∈ faces Collar.mixed) :
    ∃ p : Path (mul rawMixed (inv (rawMixed.comp e.erase))) rawMixed, ∀ s, Safe (p s) := by
  apply (safe_raw.mul (safe_erase he).inv).path safe_raw
  rw [Safe.product safe_raw (safe_erase he).inv,Safe.inverse (safe_erase he),erase_value he,
    inv_one,mul_one]

end Barratt.Hit

end

/-! A homotopy from the ordered evaluation of the normalized Samelson
map to that of the literal word, relative to both the wedge and the
bottom of the Moore cone. -/
noncomputable section
namespace Barratt.Hit
open Slot Samelson FourFaces LoopFam Actual
open scoped unitInterval
attribute [local instance] A_compact A_t2 Y_compact Y_t2

def Controlled (f : Family) : Prop :=
  ∃ r : Params → Params, Routing r ∧ ∀ x t, inside (r x) (f x t)

theorem Safe.controlled {f : Family} (h : Safe f) : Controlled f := ⟨id,route_id,h⟩

theorem Controlled.on_dead {f : Family} (h : Controlled f) (x : Params) (hx : x ∈ dead) :
    testLoop (f x) = GenLoop.const := by
  obtain ⟨r,hr,hf⟩ := h
  exact test_inside (hr.maps x hx) (hf x)

theorem Controlled.deform {e : Face Params} (he : e ∈ faces Collar.mixed)
    {f : Family} (h : Controlled f) (s : I) : Controlled (e.normPath f s) := by
  obtain ⟨r,hr,hf⟩ := h
  let a := unitInterval.symm (late s)
  refine ⟨_,(face_move he a).thenRoute hr,?_⟩
  intro x t
  obtain ⟨u,hu|hu⟩ := e.normPath_case f s x t
  · rw [hu]; exact hf _ _
  · rw [hu]
    exact inside_mono (hf _ _) (hr.mono (face_erase he a x)).letters

theorem Controlled.norm {e : Face Params} (he : e ∈ faces Collar.mixed)
    {f : Family} (h : Controlled f) : Controlled (e.norm f) := by
  simpa only [Path.source] using h.deform he 0

def Motion (f g : Family) : Prop := ∃ p : Path f g, ∀ s, Controlled (p s)

theorem Motion.trans {f g h : Family} (a : Motion f g) (b : Motion g h) : Motion f h := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  refine ⟨p.trans q,fun s => ?_⟩
  rw [Path.trans_apply]; split
  · exact hp _
  · exact hq _

theorem Motion.norm {e : Face Params} (he : e ∈ faces Collar.mixed)
    {f g : Family} (a : Motion f g) : Motion (e.norm f) (e.norm g) := by
  obtain ⟨p,hp⟩ := a
  exact ⟨p.map e.continuous_norm,fun s => (hp s).norm he⟩

theorem one_face {e : Face Params} (he : e ∈ faces Collar.mixed) :
    Motion (e.norm rawMixed) rawMixed := by
  obtain ⟨p,hp⟩ := erase_path he
  exact Motion.trans ⟨e.normPath _,fun s => safe_raw.controlled.deform he s⟩
    ⟨p,fun s => (hp s).controlled⟩

theorem all_faces (l : List (Face Params)) (hl : ∀ e ∈ l, e ∈ faces Collar.mixed) :
    Motion (Face.seq l rawMixed) rawMixed := by
  induction l with
  | nil => exact ⟨Path.refl _,fun _ => safe_raw.controlled⟩
  | cons e l ih =>
    have h := hl e (.head _)
    exact ((ih (fun d hd => hl d (.tail _ hd))).norm h).trans (one_face h)

theorem normalize_motion :
    (testLoop.comp (normalize Collar.mixed rawMixed)).HomotopicRel
      (testLoop.comp rawMixed) dead := by
  obtain ⟨p,hp⟩ := all_faces (faces Collar.mixed) (fun _ h => h)
  refine ⟨{ toFun := fun z => testLoop (p z.1 z.2)
            continuous_toFun := by fun_prop
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro x; rw [Path.source]; rfl
  · intro x; rw [Path.target]; rfl
  · intro s x hx
    have e := (hp s).on_dead x hx
    have a := (hp 0).on_dead x hx
    rw [Path.source] at a
    exact e.trans a.symm

end Barratt.Hit

end

/-! The ordered four-dimensional cubes are classes with values in maps
that vanish on the bottom and on the wedge. In this group subdivision
in any one time coordinate becomes addition. -/
noncomputable section
namespace Barratt.Hit
open Slot Samelson CubeMap Actual FourFaces
open scoped unitInterval
attribute [local instance] A_compact A_t2 Y_compact Y_t2

abbrev ZeroMaps := {u : C(Params,Target.carrier) // ∀ x ∈ dead, u x = Target.pt}
abbrev Space : Based := ⟨ZeroMaps,⟨ContinuousMap.const _ _,fun _ _ => rfl⟩⟩
abbrev Box := Rep Ix Space
abbrev Score := HomotopyGroup Ix Space.carrier Space.pt

def turn (f : C(Params,Rep Ix Target))
    (h : ∀ x ∈ dead, f x = GenLoop.const) : Box := by
  let e : C(Times × Params,Target.carrier) := ⟨fun z => f z.2 z.1,by fun_prop⟩
  let u : C(Times,ZeroMaps) := ⟨fun t => ⟨e.curry t,fun x hx =>
    congrArg (fun p : Rep Ix Target => p t) (h x hx)⟩,
    e.curry.continuous.subtype_mk _⟩
  exact ⟨u,fun t ht => Subtype.ext (ContinuousMap.ext fun x => (f x).property t ht)⟩

def back (g : Box) : C(Params,Rep Ix Target) :=
  ⟨fun x => ⟨⟨fun t => (g t).val x,by fun_prop⟩,fun t ht =>
    congrArg (fun u : ZeroMaps => u.val x) (g.property t ht)⟩, by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : Params × Times => (g z.2).val z.1)
    fun_prop⟩

theorem back_turn (f : C(Params,Rep Ix Target)) (h) : back (turn f h) = f :=
  ContinuousMap.ext fun _ => GenLoop.ext _ _ fun _ => rfl

theorem back_dead (g : Box) (x : Params) (hx : x ∈ dead) : back g x = GenLoop.const :=
  GenLoop.ext _ _ fun t => (g t).property x hx

theorem back_equal {g k : Box} (h : cl g = cl k) : (back g).HomotopicRel (back k) dead := by
  have he : GenLoop.Homotopic g k := Quotient.exact h
  obtain ⟨H⟩ := he
  let z : I × Params → Rep Ix Target := fun p =>
    ⟨⟨fun t => (H (p.1,t)).val p.2,by fun_prop⟩,fun t ht =>
      congrArg (fun u : ZeroMaps => u.val p.2) ((H.eq_fst p.1 ht).trans (g.property t ht))⟩
  refine ⟨{ toFun := z,continuous_toFun := ?_,map_zero_left := ?_,map_one_left := ?_,
            prop' := ?_ }⟩
  · apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : (I × Params) × Times => (H (p.1.1,p.2)).val p.1.2)
    fun_prop
  · exact fun x => GenLoop.ext _ _ fun t => congrArg (fun u : ZeroMaps => u.val x) (H.apply_zero t)
  · exact fun x => GenLoop.ext _ _ fun t => congrArg (fun u : ZeroMaps => u.val x) (H.apply_one t)
  · intro s x hx
    rw [back_dead g x hx]
    exact GenLoop.ext _ _ fun t => (H (s,t)).property x hx

def actualBox : Box := turn (testLoop.comp rawMixed) safe_raw.controlled.on_dead

theorem back_actual : back actualBox = testLoop.comp rawMixed := back_turn _ _

theorem back_normalized : (testLoop.comp (normalize Collar.mixed rawMixed)).HomotopicRel
    (back actualBox) dead := by rw [back_actual]; exact normalize_motion

def val (g : Box) (t : Times) (x : Params) : Target.carrier := (g t).val x

theorem val_actual (t : Times) (x : Params) : val actualBox t x = read (rawMixed x) t := rfl

theorem val_ext {g k : Box} (h : ∀ t x, val g t x = val k t x) : g = k :=
  GenLoop.ext _ _ fun t => Subtype.ext (ContinuousMap.ext (h t))

theorem val_boundary (g : Box) (t : Times) (ht : t ∈ Cube.boundary Ix) (x : Params) :
    val g t x = Target.pt := congrArg (fun u : ZeroMaps => u.val x) (g.property t ht)

theorem val_zero (g : Box) (h : ∀ t x, val g t x = Target.pt) : cl g = 1 :=
  congrArg cl (val_ext (k := GenLoop.const) h)

end Barratt.Hit

end
