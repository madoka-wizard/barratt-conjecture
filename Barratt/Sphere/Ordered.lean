import Barratt.Comparison.Detection

/-! Four maps of a suspension with mutually disjoint supports. The
deformations commute with maps of the unsuspended space, including
the Moore pinch. -/
noncomputable section
namespace Barratt.Bands
open scoped unitInterval
open Overlap

variable {D E : Based}

theorem natural_move (f : D.Map E) (i : Bool) (x : D.sus.carrier) (s : I) :
    (Based.susMap f).f (move D i x s) = move E i ((Based.susMap f).f x) s := by
  induction x using Quot.inductionOn with | _ p => rfl

theorem based (D : Based) (i : Bool) (s : I) : move D i D.sus.pt s = D.sus.pt := by
  let f : D.Map D := ⟨ContinuousMap.const _ D.pt,rfl⟩
  have he (x : D.sus.carrier) : (Based.susMap f).f x = D.sus.pt := by
    induction x using Quot.inductionOn with | _ p =>
    exact D.meridian_base p.1 D.pt (.inr (.inr rfl))
  simpa only [he] using (natural_move f i D.sus.pt s).symm

def bit₀ (i : Fin 4) := decide (i.val < 2)
def bit₁ (i : Fin 4) := decide (i.val % 2 = 0)

def band (D : Based) (i : Fin 4) (s : I) : D.sus.Map D.sus where
  f := ⟨fun x => move D (bit₁ i) (move D (bit₀ i) x s) s,by fun_prop⟩
  base := by simp [based]

@[fun_prop] theorem continuous_band (D : Based) (i : Fin 4) {T : Type} [TopologicalSpace T]
    {s : T → I} {x : T → D.sus.carrier} (hs : Continuous s) (hx : Continuous x) :
    Continuous (fun t => (band D i (s t)).f (x t)) := by
  change Continuous (fun t => move D (bit₁ i) (move D (bit₀ i) (x t) (s t)) (s t))
  fun_prop

theorem start (D : Based) (i : Fin 4) (x : D.sus.carrier) :
    (band D i 0).f x = x := by simp [band,move_start]

theorem natural (f : D.Map E) (i : Fin 4) (s : I) (x : D.sus.carrier) :
    (Based.susMap f).f ((band D i s).f x) = (band E i s).f ((Based.susMap f).f x) := by
  simp only [band,ContinuousMap.coe_mk,natural_move]

theorem clash (D : Based) (i j : Bool) (h : i ≠ j) (x : D.sus.carrier) :
    move D i x 1 = D.sus.pt ∨ move D j x 1 = D.sus.pt := by
  cases i <;> cases j
  · exact False.elim (h rfl)
  · exact (move_end D x).symm
  · exact move_end D x
  · exact False.elim (h rfl)

theorem disjoint (D : Based) {i j : Fin 4} (h : i ≠ j) (x : D.sus.carrier) :
    (band D i 1).f x = D.sus.pt ∨ (band D j 1).f x = D.sus.pt := by
  simp only [band,ContinuousMap.coe_mk]
  by_cases hb : bit₀ i = bit₀ j
  · rw [hb]
    have hn : ∀ i j, i ≠ j → bit₀ i = bit₀ j → bit₁ i ≠ bit₁ j := by decide
    exact clash D _ _ (hn _ _ h hb) _
  · rcases clash D _ _ hb x with he|he
    · exact .inl (by rw [he,based])
    · exact .inr (by rw [he,based])

abbrev Ztop := (S1.sus.smash HP2).susp 17
def slot (i : Fin 4) : Y.Map Y := band Z i 1
def view (i : Fin 4) : X.Map X := Based.susMap (slot i)

theorem q_band (i : Fin 4) (s : I) (x : Y.carrier) :
    q.f ((band Z i s).f x) = (band Ztop i s).f (q.f x) :=
  natural (Based.suspMap (Based.smashRight pinchMoore HP2) 17) i s x

theorem view_disjoint {i j : Fin 4} (h : i ≠ j) (x : X.carrier) :
    (view i).f x = X.pt ∨ (view j).f x = X.pt := by
  induction x using Quot.inductionOn with | _ p =>
  rcases disjoint Z h p.2 with he|he
  · exact .inl (Y.meridian_base p.1 ((slot i).f p.2) (.inr (.inr he)))
  · exact .inr (Y.meridian_base p.1 ((slot j).f p.2) (.inr (.inr he)))

theorem view_kill (i : Fin 4) (x : SigmaA.carrier) :
    pinch.f ((view i).f (inclusion.f x)) = Q.pt := by
  induction x using Quot.inductionOn with | _ p =>
  refine TopA.meridian_base p.1 (q.f ((slot i).f (Slot.inc.f p.2))) (.inr (.inr ?_))
  exact (q_band i 1 _).trans (by rw [Cofiber.q_kill]; exact (band Ztop i 1).base)

end Barratt.Bands

end

/-! Ordered evaluation of four points of an ordinary based loop.
The first coordinate is the *latest* evaluation and is pinched.
Coincidences vanish literally by disjointness of the suspension bands. -/
noncomputable section
namespace Barratt.Hit
open scoped unitInterval
open Balanced Bands CubeMap

abbrev Ix := Fin 4
abbrev Times := Ix → I
abbrev Target := Four Q X X X
abbrev Tuple := Ix → X.carrier
abbrev Output : Based := ⟨Rep Ix Target,GenLoop.const⟩

def join : C(Tuple,Target.carrier) :=
  ⟨fun z => pack Q X X X (pinch.f (z 0),z 1,z 2,z 3),by fun_prop⟩

theorem join_first (z : Tuple) (h : pinch.f (z 0) = Q.pt) : join z = Target.pt :=
  pack_base (A := Q) (B := X) (C := X) (D := X) _ (.inl h)

theorem join_zero (z : Tuple) (i : Ix) (h : z i = X.pt) : join z = Target.pt := by
  apply pack_base (A := Q) (B := X) (C := X) (D := X) (pinch.f (z 0),z 1,z 2,z 3)
  fin_cases i
  · exact .inl ((congrArg pinch.f h).trans pinch.base)
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

abbrev Loop := Path X.pt X.pt

def seen (p : Loop) (t : Times) (i : Ix) := (view i).f (p (t i))

theorem collide (p : Loop) (t : Times) (i j : Ix) (h : i ≠ j) (e : t i = t j) :
    join (seen p t) = Target.pt := by
  rcases view_disjoint h (p (t i)) with he|he
  · exact join_zero _ i he
  · exact join_zero _ j (by unfold seen; rwa [← e])

def ordered (t : Times) := t 1 ≤ t 0 ∧ t 2 ≤ t 1 ∧ t 3 ≤ t 2

instance (t : Times) : Decidable (ordered t) := by unfold ordered; infer_instance

def read (p : Loop) (t : Times) := if ordered t then join (seen p t) else Target.pt

theorem read_cont : Continuous (fun z : Loop × Times => read z.1 z.2) := by
  have he (z : Loop × Times) :
      read z.1 z.2 =
        if z.2 1 ≤ z.2 0 then
          if z.2 2 ≤ z.2 1 then
            if z.2 3 ≤ z.2 2 then join (seen z.1 z.2) else Target.pt
          else Target.pt
        else Target.pt := by
    unfold read ordered
    split_ifs <;> tauto
  simp_rw [he]
  refine continuous_if_le (by fun_prop) (by fun_prop) (Continuous.continuousOn ?_) continuous_const.continuousOn ?_
  · refine continuous_if_le (by fun_prop) (by fun_prop) (Continuous.continuousOn ?_) continuous_const.continuousOn ?_
    · refine continuous_if_le (by fun_prop) (by fun_prop) (Continuous.continuousOn ?_) continuous_const.continuousOn ?_
      · unfold seen
        fun_prop
      · intro z h; exact collide _ _ 3 2 (by decide) h
    · intro z h; split
      · exact collide _ _ 2 1 (by decide) h
      · rfl
  · intro z h; split_ifs
    · exact collide _ _ 1 0 (by decide) h
    all_goals rfl

theorem read_zero (p : Loop) (t : Times) (i : Ix) (h : seen p t i = X.pt) :
    read p t = Target.pt := by
  unfold read; split
  · exact join_zero _ i h
  · rfl

theorem read_first (p : Loop) (t : Times) (h : pinch.f (seen p t 0) = Q.pt) :
    read p t = Target.pt := by
  unfold read; split
  · exact join_first _ h
  · rfl

theorem read_boundary (p : Loop) (t : Times) (h : t ∈ Cube.boundary Ix) :
    read p t = Target.pt := by
  obtain ⟨i,hi⟩ := h
  apply read_zero _ _ i
  rcases hi with hi|hi
  · unfold seen; rw [hi,Path.source]; exact (view i).base
  · unfold seen; rw [hi,Path.target]; exact (view i).base

def testLoop : C(Loop,Rep Ix Target) :=
  ⟨fun p => ⟨⟨read p,read_cont.comp (continuous_const.prodMk continuous_id)⟩,read_boundary p⟩,
    (ContinuousMap.continuous_of_continuous_uncurry _ read_cont).subtype_mk _⟩

theorem read_kill (p : (loops SigmaA).carrier) :
    testLoop ((loopMap inclusion).f p) = GenLoop.const := by
  apply GenLoop.ext
  intro t
  exact read_first ((loopMap inclusion).f p) t (view_kill 0 (p (t 0)))

def test : Relative.R.Map Output where
  f := ⟨Quot.lift testLoop (by
    rintro _ _ ⟨⟨p,rfl⟩,⟨q,rfl⟩⟩
    exact (read_kill p).trans (read_kill q).symm),continuous_quot_lift _ testLoop.continuous⟩
  base := by
    apply GenLoop.ext
    intro t
    exact read_zero (Path.refl X.pt) t 0 (view 0).base

theorem test_apply (p : Loop) (u : Times) :
    test.f (Relative.quotient.f p) u = read p u := rfl

end Barratt.Hit

end
