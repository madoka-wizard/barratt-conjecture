import Std

/-!
# From the James projections to a transfer preimage

Section 3 of the paper, as a diagram chase on sets of homotopy classes.
The structures record the geometric inputs. In particular this file does
not construct the spectra, their homotopy groups or the splittings.

The two independent towers play different roles. Starting with an Adams
lift of α, the pullback tower gives a third-stage lift of p w. The
three-layer filtration of T makes 8 id_T null, allowing a retraction of
the Moore cofiber. Exactness then gives the required transfer preimage.
-/

namespace Barratt.Transfer

/-- W s models [P, I^s ∧ W]. The collapse maps are defined by iteration. -/
structure Stages where
  A : Type
  F : Nat → A → Prop
  W : Nat → Type
  base : W 0 → A
  down : ∀ s, W (s+1) → W s

def Stages.collapse (a : Stages) : ∀ s, a.W s → a.A
  | 0, x => a.base x
  | s+1, x => a.collapse s (a.down s x)

/-- T = cofib(I³ → S). Stage n models maps from T into the nth layer
of the descending filtration, with Gr n the maps into its quotient.
Cone models [T ∧ (S/8), T] and bottom is restriction to T. -/
structure Truncation where
  EndT : Type
  idT : EndT
  zero : EndT
  twice : EndT → EndT
  Stage : Nat → Type
  Gr : Nat → Type
  incl : ∀ n, Stage n → EndT
  double : ∀ n, Stage n → Stage n
  incl_double : ∀ n x, incl n (double n x) = twice (incl n x)
  quotient : ∀ n, Stage n → Gr n
  grZero : ∀ n, Gr n
  modTwo : ∀ n, n < 3 → ∀ x, quotient n (double n x) = grZero n
  exactLayer : ∀ n, n < 3 → ∀ x, quotient n x = grZero n →
    ∃ y, incl (n+1) y = incl n x
  start : ∃ x, incl 0 x = idT
  finish : ∀ x, incl 3 x = zero
  Cone : Type
  bottom : Cone → EndT
  exactMoore : ∀ f, twice (twice (twice f)) = zero → ∃ r, bottom r = f

namespace Truncation

theorem next (t : Truncation) (n : Nat) (hn : n < 3) (x : t.Stage n) :
    ∃ y, t.incl (n+1) y = t.twice (t.incl n x) := by
  rw [← t.incl_double]
  exact t.exactLayer n hn _ (t.modTwo n hn x)

theorem eight (t : Truncation) :
    t.twice (t.twice (t.twice t.idT)) = t.zero := by
  obtain ⟨x₀, h₀⟩ := t.start
  obtain ⟨x₁, h₁⟩ := t.next 0 (by decide) x₀
  obtain ⟨x₂, h₂⟩ := t.next 1 (by decide) x₁
  obtain ⟨x₃, h₃⟩ := t.next 2 (by decide) x₂
  rw [← h₀, ← h₁, ← h₂, ← h₃]
  exact t.finish x₃

theorem retract (t : Truncation) : ∃ r, t.bottom r = t.idT :=
  t.exactMoore t.idT t.eight

end Truncation

/-- R i j models [P, I^i ∧ ℛ(I^j ∧ W)]. Increasing i records a new
Adams lift, while decreasing j moves along the pullback diagram.
Through degree 102 the H-valued obstruction splits into two summands
coming from the extended square of the spectrum and its smash with I.
The maps on both summands are assumed to vanish, as in Lemma 3.
-/
structure Pullback extends Stages where
  realizes : ∀ s a, F s a → ∃ x, toStages.collapse s x = a
  S : Nat → Type
  adj : ∀ j, W j → S j
  counit : ∀ j, S j → W j
  counit_adj : ∀ j x, counit j (adj j x) = x
  project : ∀ j, S (j+1) → S j
  adj_natural : ∀ j x, project j (adj (j+1) x) = adj j (down j x)
  R : Nat → Nat → Type
  view : ∀ i j, R i j → S j
  pair : ∀ j z x, counit j z = down j x → ∃ r, view 0 j r = z
  move : ∀ i j, R i (j+1) → R i j
  forget : ∀ i j, R (i+1) j → R i j
  view_move : ∀ i j x, view i j (move i j x) = project j (view i (j+1) x)
  view_forget : ∀ i j x, view i j (forget i j x) = view (i+1) j x
  HD : Nat → Nat → Type
  HI : Nat → Nat → Type
  zeroD : ∀ i j, HD i j
  zeroI : ∀ i j, HI i j
  stepD : ∀ i j, HD i (j+1) → HD i j
  stepI : ∀ i j, HI i (j+1) → HI i j
  stepD_zero : ∀ i j x, stepD i j x = zeroD i j
  stepI_zero : ∀ i j x, stepI i j x = zeroI i j
  obstruction : ∀ i j, R i j → HD i j × HI i j
  splitting : ∀ i j x, obstruction i j (move i j x) =
    (stepD i j (obstruction i (j+1) x).1, stepI i j (obstruction i (j+1) x).2)
  exactAdams : ∀ i j x, obstruction i j x = (zeroD i j, zeroI i j) →
    ∃ y, forget i j y = x

namespace Pullback

theorem advance (p : Pullback) (i j : Nat) (x : p.R i (j+1)) :
    ∃ y, p.view (i+1) j y = p.project j (p.view i (j+1) x) := by
  have ho : p.obstruction i j (p.move i j x) = (p.zeroD i j, p.zeroI i j) := by
    rw [p.splitting, p.stepD_zero, p.stepI_zero]
  obtain ⟨y, hy⟩ := p.exactAdams i j _ ho
  exact ⟨y, by rw [← p.view_forget, hy, p.view_move]⟩

/-- From the lift of α to the fourth stage, use the pullback once and
the vanishing on homology three times. -/
theorem descend (p : Pullback) (x₄ : p.W 4) :
    ∃ y : p.R 3 0, p.view 3 0 y =
      p.adj 0 (p.down 0 (p.down 1 (p.down 2 (p.down 3 x₄)))) := by
  obtain ⟨y₀, h₀⟩ := p.pair 3 (p.adj 3 (p.down 3 x₄)) x₄ (p.counit_adj 3 _)
  obtain ⟨y₁, h₁⟩ := p.advance 0 2 y₀
  obtain ⟨y₂, h₂⟩ := p.advance 1 1 y₁
  obtain ⟨y₃, h₃⟩ := p.advance 2 0 y₂
  exact ⟨y₃, by rw [h₃, h₂, h₁, h₀, p.adj_natural, p.adj_natural, p.adj_natural]⟩

end Pullback

/-- Remaining inputs. G models maps P → JW, B and C the stable maps out
of P to W² and D₂W. TB and TC include the factor T. BarB and BarC are
the T-homotopy groups in degree 102 after restriction along the Moore
retraction. Pre and V are the degree-104 T-groups for D₂(ΣW) and D₂U.
-/
structure Setup extends Pullback where
  G : Type
  B : Type
  C : Type
  r₁ : G → A
  r₂ : G → B
  stabilize : G → S 0
  stabilize_adj : ∀ g x, base x = r₁ g → stabilize g = adj 0 x
  pr₂ : S 0 → C
  p : B → C
  snaith : ∀ g, pr₂ (stabilize g) = p (r₂ g)
  D : Nat → Type
  projectD : ∀ i, D i → C
  fromR : ∀ i, R i 0 → D i
  project_natural : ∀ i x, projectD i (fromR i x) = pr₂ (view i 0 x)
  T : Truncation
  TB : Type
  TC : Type
  toTB : B → TB
  toTC : C → TC
  zeroTC : TC
  pT : TB → TC
  pT_natural : ∀ w, pT (toTB w) = toTC (p w)
  kills_stage : ∀ y, toTC (projectD 3 y) = zeroTC
  BarB : Type
  BarC : Type
  retractB : T.Cone → TB → BarB
  retractC : T.Cone → TC → BarC
  zeroBarC : BarC
  retract_zero : ∀ r, retractC r zeroTC = zeroBarC
  barP : BarB → BarC
  retract_natural : ∀ r x, barP (retractB r x) = retractC r (pT x)
  w12 : B → Nat
  bar12 : BarB → Nat
  retract_coeff : ∀ r, T.bottom r = T.idT → ∀ w, bar12 (retractB r (toTB w)) = w12 w
  Pre : Type
  tr : Pre → BarB
  exactSign : ∀ b, barP b = zeroBarC → ∃ z, tr z = b
  V : Type
  reduceMoore : Pre → V
  coeff : V → Nat
  reduction_coeff : ∀ z, coeff (reduceMoore z) = bar12 (tr z)

def Setup.James (t : Setup) (alpha : t.A) (w : t.B) : Prop :=
  ∃ g : t.G, t.r₁ g = alpha ∧ t.r₂ g = w

/-- Lemma 3 in the diagram. -/
theorem filtration_three (t : Setup) (alpha : t.A) (w : t.B)
    (compat : t.James alpha w) (h : t.F 4 alpha) :
    ∃ y, t.projectD 3 y = t.p w := by
  obtain ⟨g, rfl, rfl⟩ := compat
  obtain ⟨x₄, hx⟩ := t.realizes 4 _ h
  obtain ⟨y, hy⟩ := t.toPullback.descend x₄
  have hs := t.stabilize_adj g (t.down 0 (t.down 1 (t.down 2 (t.down 3 x₄)))) hx
  exact ⟨t.fromR 3 y, by rw [t.project_natural, hy, ← hs, t.snaith]⟩

theorem bar_lift (t : Setup) (w : t.B) (h : ∃ y, t.projectD 3 y = t.p w) :
    ∃ b, t.barP b = t.zeroBarC ∧ t.bar12 b = t.w12 w := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨r, hr⟩ := t.T.retract
  refine ⟨t.retractB r (t.toTB w), ?_, t.retract_coeff r hr w⟩
  rw [t.retract_natural, t.pT_natural, ← hy, t.kills_stage, t.retract_zero]

/-- A preimage under the sign transfer, reduced along S/4 → S/2.
Its distinguished coefficient is the original James coefficient. -/
theorem lift (t : Setup) (alpha : t.A) (w : t.B)
    (compat : t.James alpha w) (h : t.F 4 alpha) :
    ∃ v : t.V, t.coeff v = t.w12 w := by
  obtain ⟨b, hb, hc⟩ := bar_lift t w (filtration_three t alpha w compat h)
  obtain ⟨z, hz⟩ := t.exactSign b hb
  exact ⟨t.reduceMoore z, by rw [t.reduction_coeff, hz, hc]⟩

end Barratt.Transfer
