import Barratt.Hit.Strips

/-! Cutting a four-time evaluation by weak inequalities. Common
faces have basepoint value, so a two-piece cut is additive. -/
noncomputable section
namespace Barratt.Hit
open AS
open scoped unitInterval
open Classical

abbrev Edges := List (Ix × Ix)

def Valid (l : Edges) := ∀ p ∈ l, p.1 ≠ p.2
def Pass (l : Edges) (t : Times) := ∀ p ∈ l, t p.1 ≤ t p.2

@[simp] theorem pass_cons (i j : Ix) (l : Edges) (t : Times) :
    Pass ((i,j)::l) t ↔ t i ≤ t j ∧ Pass l t := List.forall_mem_cons
@[simp] theorem pass_empty (t : Times) : Pass [] t := by simp [Pass]

variable {U : Type} [TopologicalSpace U] {D P T : Based}

theorem cut_cont {x : U → Times} (hx : Continuous x) {f : U → D.carrier} (hf : Continuous f)
    (l : Edges)
    (h : ∀ i j, (i,j) ∈ l → ∀ u, x u i = x u j → f u = D.pt) :
    Continuous (fun u => if Pass l (x u) then f u else D.pt) := by
  induction l with
  | nil => simpa only [pass_empty,if_true] using hf
  | cons p l ih =>
    obtain ⟨i,j⟩ := p
    have e (u : U) : (if Pass ((i,j)::l) (x u) then f u else D.pt) =
        if x u i ≤ x u j then (if Pass l (x u) then f u else D.pt) else D.pt := by
      simp only [pass_cons]
      split_ifs <;> tauto
    simp_rw [e]
    refine continuous_if_le ((continuous_apply i).comp hx) ((continuous_apply j).comp hx)
      (ih fun a b ha => h a b (List.mem_cons_of_mem _ ha)).continuousOn
      continuous_const.continuousOn ?_
    intro u hu
    split
    · exact h _ _ List.mem_cons_self _ hu
    · rfl

def Meets (w : Window Ix P D) (l : Edges) :=
  ∀ i j, (i,j) ∈ l → ∀ t p, t i = t j → w.eval (t,p) = D.pt

def cut (w : Window Ix P D) (l : Edges) (h : Meets w l) : Window Ix P D where
  eval := ⟨fun z => if Pass l z.1 then w.eval z else D.pt,
    cut_cont (D := D) continuous_fst w.eval.continuous l
      (fun i j he z => h i j he _ z.2)⟩
  side := by
    intro t ht p
    change (if Pass l t then w.eval (t,p) else D.pt) = D.pt
    rw [w.side _ ht,ite_self]
  point := by
    intro t
    change (if Pass l t then w.eval (t,P.pt) else D.pt) = D.pt
    rw [w.point,ite_self]

theorem cut_eval (w : Window Ix P D) (l : Edges) (h : Meets w l) (t : Times) (p : P.carrier) :
    (cut w l h).eval (t,p) = if Pass l t then w.eval (t,p) else D.pt := rfl

theorem window_ext {w z : Window Ix P D} (h : ∀ t p, w.eval (t,p) = z.eval (t,p)) : w = z := by
  obtain ⟨w,_,_⟩ := w
  obtain ⟨z,_,_⟩ := z
  have he : w = z := ContinuousMap.ext fun p => h p.1 p.2
  subst z; rfl

theorem cut_eq {w : Window Ix P D} {l l' : Edges} (h : Meets w l) (h' : Meets w l')
    (e : ∀ t, Pass l t ↔ Pass l' t) : cut w l h = cut w l' h' := by
  apply window_ext
  intro t p
  rw [cut_eval,cut_eval,if_congr (e t) rfl rfl]

variable {R : Type} [Ring R] {n : ℕ}

theorem cut_split [T1Space D.carrier] (b : Frame Ix P T) (u : Red D R n)
    (w : Window Ix P D) (l : Edges) (i j : Ix) (h : Meets w l)
    (h₁ : Meets w ((i,j)::l)) (h₂ : Meets w ((j,i)::l)) :
    b.read u (cut w l h) =
      b.read u (cut w ((i,j)::l) h₁) + b.read u (cut w ((j,i)::l) h₂) := by
  apply b.read_paste
  intro t p
  simp only [cut_eval,pass_cons]
  rcases lt_trichotomy (t i) (t j) with e|e|e
  · exact .inl (by simp [e.le,not_le_of_gt e])
  · rw [h₁ _ _ List.mem_cons_self t p e]; simp
  · exact .inr (by simp [e.le,not_le_of_gt e])

end Barratt.Hit

end

/-! Chambers for four, possibly distinct, families of loops. Only
loops compared by one of the specified inequalities need agree. -/
noncomputable section
namespace Barratt.Hit
open AS Function Classical
open scoped unitInterval
attribute [local instance] Y_compact Y_t2 Based.smash_compact Based.smash_t2
  Based.susp_compact Based.susp_t2

variable {P T : Based} (b : Strips)

abbrev InputsAt (P : Based) := Ix → P.Map (loops X)

def look (g : InputsAt P) (t : Times) (p : P.carrier) (i : Ix) :=
  (b.atX i).f ((g i).f p (t i))

theorem look_end (g : InputsAt P) (t : Times) (ht : t ∈ Cube.boundary Ix) (p : P.carrier) :
    display (look b g t p) = Wide.pt := by
  obtain ⟨i,hi⟩ := ht
  apply display_zero _ i
  let v : Loop := (g i).f p
  change (b.atX i).f (v (t i)) = _
  rcases hi with h|h
  · rw [h,Path.source,(b.atX i).base]
  · rw [h,Path.target,(b.atX i).base]

theorem look_point (g : InputsAt P) (t : Times) :
    display (look b g t P.pt) = Wide.pt := by
  apply display_zero _ 0
  unfold look
  rw [(g 0).base]
  exact (b.atX 0).base

theorem look_equal (g : InputsAt P) {i j : Ix} (h : i ≠ j) (he : g i = g j)
    (t : Times) (p : P.carrier) (ht : t i = t j) : display (look b g t p) = Wide.pt := by
  rcases b.disjoint i j h ((g i).f p (t i)) with a|a
  · exact display_zero _ i a
  · exact display_zero _ j (by unfold look; rw [← he,← ht]; exact a)

def raw (g : InputsAt P) : Window Ix P Wide where
  eval := ⟨fun z => display (look b g z.1 z.2),by
    apply display.continuous.comp
    apply continuous_pi
    intro i
    let f : C(P.carrier,Loop) := (g i).f
    change Continuous (fun z : Times × P.carrier => (b.atX i).f (f z.2 (z.1 i)))
    fun_prop⟩
  side := look_end b g
  point := look_point b g

def Tied (l : Edges) (g : InputsAt P) := ∀ i j, (i,j) ∈ l → i ≠ j ∧ g i = g j

theorem meets_raw (g : InputsAt P) {l : Edges} (h : Tied l g) : Meets (raw b g) l :=
  fun i j he => look_equal b g (h i j he).1 (h i j he).2

def chamber (g : InputsAt P) (l : Edges) (h : Tied l g) : Window Ix P Wide :=
  cut (raw b g) l (meets_raw b g h)

theorem chamber_eval (g : InputsAt P) (l : Edges) (h : Tied l g) (t : Times) (p : P.carrier) :
    (chamber b g l h).eval (t,p) = if Pass l t then display (look b g t p) else Wide.pt :=
  cut_eval _ _ _ _ _

def VaryInputs (g : I → InputsAt P) :=
  ∀ i, Continuous (fun z : I × P.carrier => (g z.1 i).f z.2)

variable {R : Type} [Ring R] {n : ℕ} (a : Frame Ix P T) [CompactSpace T.carrier]
  (u : Red Wide R n)

theorem vary_read (b : I → Strips) (hb : Strips.Vary b) (g : I → InputsAt P)
    (hg : VaryInputs g) (l : Edges) (h : ∀ s, Tied l (g s)) :
    a.read u (chamber (b 0) (g 0) l (h 0)) = a.read u (chamber (b 1) (g 1) l (h 1)) := by
  let F : I × (Times × P.carrier) → Wide.carrier :=
    fun z => display (look (b z.1) (g z.1) z.2.1 z.2.2)
  have hc : Continuous F := by
    apply display.continuous.comp
    apply continuous_pi
    intro i
    have hc' : Continuous (fun z : I × P.carrier => ((g z.1 i).f z.2 : Loop)) := hg i
    let r : C(I × P.carrier,Loop) := ⟨_,hc'⟩
    have e : Continuous (fun z : I × (Times × P.carrier) =>
        (z.1,r (z.1,z.2.2) (z.2.1 i))) := by fun_prop
    exact (hb i).comp e
  let H : C(I × (Times × P.carrier),Wide.carrier) :=
    ⟨fun z => if Pass l z.2.1 then F z else Wide.pt,
      cut_cont (D := Wide) (continuous_fst.comp continuous_snd) hc l fun i j he z =>
        look_equal _ _ (h z.1 i j he).1 (h z.1 i j he).2 _ _⟩
  exact a.read_hom u H (fun _ _ => rfl) (fun _ _ => rfl)
    (fun s t ht p => (chamber (b s) (g s) l (h s)).side t ht p)
    (fun s t => (chamber (b s) (g s) l (h s)).point t)

def line : Edges := [(1,0),(2,1),(3,2)]
def fixed (f : P.Map (loops X)) : InputsAt P := fun _ => f

theorem fixed_tied (f : P.Map (loops X)) {l : Edges} (h : Valid l) : Tied l (fixed f) :=
  fun i j he => ⟨h (i,j) he,rfl⟩

theorem line_valid : Valid line := by simp [Valid,line]
theorem pass_line (t : Times) : Pass line t ↔ ordered t := by simp [line,ordered]

def sorted (f : P.Map (loops X)) := chamber b (fixed f) line (fixed_tied f line_valid)

theorem sorted_outer (e : Equiv.Perm Ix) (f : P.Map (loops X)) :
    a.read u (sorted (.initial e) f) = a.read u (sorted .outer f) := by
  have h : VaryInputs (fun _ => fixed f) := fun _ => f.f.continuous.comp continuous_snd
  have A := vary_read a u _ (Strips.first_vary e) _ h line (fun _ => fixed_tied f line_valid)
  have B := vary_read a u _ (Strips.second_vary e) _ h line (fun _ => fixed_tied f line_valid)
  rw [Strips.first_zero,Strips.middle] at A
  rw [Strips.second_zero] at B
  exact A.trans B.symm

end Barratt.Hit

end

/-! The three cuts inserting the fourth time into the other three,
with the incoming and outgoing permutations made explicit. -/
noncomputable section
namespace Barratt.Hit
open AS Function Equiv Classical
open scoped unitInterval
attribute [local instance] Y_compact Y_t2 Based.smash_compact Based.smash_t2
  Based.susp_compact Based.susp_t2

def e1 : Perm Ix := swap 2 3
def e2 : Perm Ix := e1 * swap 1 2
def e3 : Perm Ix := e2 * swap 0 1

def triple : Edges := [(1,0),(2,1)]
theorem good_triple : Valid triple := by simp [Valid,triple]

abbrev normal : Strips := .initial 1

variable {P T : Based} (f : P.Map (loops X)) {R : Type} [Ring R]
  (b : Frame Ix P T) [CompactSpace T.carrier] {n : ℕ} (u : Red Wide R n)

def sectionAt (l : Edges) (h : Valid l) := chamber normal (fixed f) l (fixed_tied f h)

omit [CompactSpace T.carrier] in
theorem section_cut (l : Edges) (i j : Ix) (h : Valid l) (h₁ : Valid ((i,j)::l))
    (h₂ : Valid ((j,i)::l)) :
    b.read u (sectionAt f l h) =
      b.read u (sectionAt f ((i,j)::l) h₁) + b.read u (sectionAt f ((j,i)::l) h₂) :=
  cut_split b u (raw normal (fixed f)) l i j (meets_raw _ _ (fixed_tied f h))
    (meets_raw _ _ (fixed_tied f h₁)) (meets_raw _ _ (fixed_tied f h₂))

theorem section_relabel (l : Edges) (h : Valid l) (e : Perm Ix)
    (he : ∀ t, Pass l t ↔ ordered (t ∘ e)) :
    sectionAt f l h = Frame.relabel (sorted (.initial e) f) e (reorder e) := by
  apply window_ext
  intro t p
  rw [Frame.relabel_eval,sectionAt,chamber_eval,sorted,chamber_eval]
  rw [if_congr (he t) rfl rfl,if_congr (pass_line (t ∘ e)) rfl rfl]
  split
  · rw [display_reorder]
    apply congrArg display
    funext i
    change (Bands.view i).f (f.f p (t i)) =
      (Bands.view (e (e.symm i))).f (f.f p (t (e (e.symm i))))
    rw [e.apply_symm_apply]
  · rw [(Based.suspMap (reorder e) 4).base,(Frame.permute Full e⁻¹).base]

def switched (e : Perm Ix) := (sorted normal f).post (Based.suspMap (reorder e) 4)

theorem section_read (l : Edges) (h : Valid l) (e : Perm Ix)
    (he : ∀ t, Pass l t ↔ ordered (t ∘ e)) :
    b.read u (sectionAt f l h) = b.read u (switched f e) := by
  rw [section_relabel f l h e he,b.read_relabel,switched]
  let a := Based.suspMap (reorder e) 4
  have eq (w : Window Ix P Wide) : b.read u (w.post a) = b.read (Red.pre a u) w := by
    rw [b.read_post]; rfl
  rw [eq,eq,sorted_outer b _ e f,sorted_outer b _ 1 f]

theorem partition :
    b.read u (sectionAt f triple good_triple) =
      b.read u (sorted normal f) + (b.read u (switched f e1) +
        (b.read u (switched f e2) + b.read u (switched f e3))) := by
  have e := section_cut f b u triple 3 2 good_triple
    (by simp [Valid,triple]) (by simp [Valid,triple])
  have e' := section_cut f b u ((2,3)::triple) 3 1
    (by simp [Valid,triple]) (by simp [Valid,triple]) (by simp [Valid,triple])
  have e'' := section_cut f b u ((1,3)::(2,3)::triple) 3 0
    (by simp [Valid,triple]) (by simp [Valid,triple]) (by simp [Valid,triple])
  rw [e,e',e'']
  congr 1
  · apply congrArg (b.read u)
    apply cut_eq (meets_raw normal _ (fixed_tied f (l := (3,2)::triple) (by simp [Valid,triple])))
      (meets_raw normal _ (fixed_tied f line_valid))
    intro t; simp only [triple,line,pass_cons,pass_empty]; tauto
  congr 1
  · apply section_read
    intro t
    change Pass _ t ↔ t 1 ≤ t 0 ∧ t 3 ≤ t 1 ∧ t 2 ≤ t 3
    simp only [triple,pass_cons,pass_empty]
    exact ⟨fun h => ⟨h.2.2.1,h.1,h.2.1⟩,
      fun h => ⟨h.2.1,h.2.2,h.1,h.2.2.trans h.2.1,trivial⟩⟩
  congr 1
  · apply section_read
    intro t
    change Pass _ t ↔ t 3 ≤ t 0 ∧ t 1 ≤ t 3 ∧ t 2 ≤ t 1
    simp only [triple,pass_cons,pass_empty]
    exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.2.2.1⟩,
      fun h => ⟨h.1,h.2.1,h.2.2.trans h.2.1,h.2.1.trans h.1,h.2.2,trivial⟩⟩
  · apply section_read
    intro t
    change Pass _ t ↔ t 0 ≤ t 3 ∧ t 1 ≤ t 0 ∧ t 2 ≤ t 1
    simp only [triple,pass_cons,pass_empty]
    exact ⟨fun h => ⟨h.1,h.2.2.2.1,h.2.2.2.2.1⟩,
      fun h => ⟨h.1,h.2.1.trans h.1,h.2.2.trans (h.2.1.trans h.1),h.2.1,h.2.2,trivial⟩⟩

end Barratt.Hit

end
