import Barratt.AS.Pasting
import Barratt.Topology.ExtendCollar

/-! The characteristic function of the non-basepoint of the zero-sphere.
Its reduced class generates the iterated suspension classes. -/
noncomputable section
namespace Barratt.AS
open Filter Set Topology
open scoped unitInterval

def two : Based := ⟨Fin 2,0⟩
theorem two_compact : CompactSpace two.carrier := inferInstanceAs (CompactSpace (Fin 2))
theorem two_t2 : T2Space two.carrier := inferInstanceAs (T2Space (Fin 2))

def two_collar : PointCollar two where
  cut := ⟨fun x : Fin 2 => if x = 0 then (0:I) else 1,
    continuous_of_discreteTopology (α := Fin 2)⟩
  move := ⟨Prod.fst,continuous_fst⟩
  start _ := rfl
  zero := by rintro x rfl; rfl
  fixed _ _ _ := rfl
  final := by
    intro x h
    change (if (show Fin 2 from x) = 0 then (0:I) else 1) ≠ 1 at h
    exact (show (show Fin 2 from x) = 0 from by by_contra he; exact h (if_neg he))

variable {X R : Type} [Ring R]

def vertex (f : X → R) : Co X R
  | [x] => f x
  | _ => 0

theorem vertex_len (f : X → R) : Len 1 (vertex f) := by
  rintro (_|⟨x,_|⟨y,l⟩⟩) h
  · rfl
  · exact (h rfl).elim
  · rfl

theorem vertex_cup (f : X → R) (u : Co X R) (x : X) (l : List X) :
    cup (vertex f) u (x::l) = f x * u (x::l) := by
  rw [cup_cons]
  suffices cup (front x (vertex f)) u l = 0 by rw [this,add_zero];rfl
  cases l with
  | nil => rfl
  | cons y l =>
    have e : front y (front x (vertex f)) = 0 := funext fun _ => rfl
    rw [cup_cons,e,zero_cup,Pi.zero_apply,show front x (vertex f) [y] = 0 from rfl,zero_mul,add_zero]

theorem vertex_pull {Y : Type} (f : X → R) (g : Y → X) :
    pull g (vertex f) = vertex (f ∘ g) := by
  funext l
  rcases l with _|⟨x,_|⟨y,l⟩⟩ <;> rfl

theorem vertex_closed [TopologicalSpace X] [DiscreteTopology X] (f : X → R) :
    Closed (vertex f) := by
  intro x
  refine ⟨{x},(isOpen_discrete _).mem_nhds rfl,?_⟩
  intro l hl
  by_cases hh : l.length = 2
  · obtain ⟨y,z,rfl⟩ := List.length_eq_two.mp hh
    have e : y = x := hl y (by simp)
    have e' : z = x := hl z (by simp)
    subst y z
    simp [d_cons]
  · exact (vertex_len f).d l hh

def pick (R : Type) [Ring R] (x : Fin 2) : R := if x = 0 then 0 else 1

def generator (R : Type) [Ring R] : Red two R 0 where
  co := vertex (pick R)
  dim := vertex_len _
  closed := vertex_closed (pick R)
  base := by
    change Germ (0 : Fin 2) (vertex (pick R))
    refine ⟨{0},(isOpen_discrete _).mem_nhds rfl,?_⟩
    rintro (_|⟨x,_|⟨y,l⟩⟩) hl
    · rfl
    · have h : x = 0 := hl x List.mem_cons_self
      rw [h];rfl
    · rfl

theorem generator_strong [Nontrivial R] : Strong (generator R).co := by
  change Strong (vertex (pick R))
  refine ⟨vertex_closed _,?_,?_⟩
  · rintro ⟨v,hv⟩
    have e (x : Fin 2) : pick R x = v [] := by
      obtain ⟨S,hS,hs⟩ := hv x
      have h := hs [x] (by simp [mem_of_mem_nhds hS])
      rw [Pi.sub_apply,d_cons,d_nil,sub_zero] at h
      exact sub_eq_zero.mp h
    have h := (e 0).trans (e 1).symm
    simp [pick] at h
  · intro T _ _ _ u hu hn he
    have h := he.pull (show Continuous (fun x : T => ((1:Fin 2),x)) by fun_prop)
    have e : pull (fun x : T => ((1:Fin 2),x)) (cross (vertex (pick R)) u) = u := by
      rw [cross,pull_cup,pull_pull,pull_pull,vertex_pull]
      change cup (vertex (fun _ : T => pick R 1)) (pull id u) = u
      rw [pull_id]
      funext l
      cases l with
      | nil => exact hu.nil.symm
      | cons x l => rw [vertex_cup]; simp [pick]
    exact hn (e ▸ h)

end Barratt.AS

end

/-! Exterior multiplication and suspension preserve detection after
pullback. The representative chosen by descent need not be functorial. -/
noncomputable section
namespace Barratt.AS
open scoped unitInterval
attribute [local instance] based_nonempty

variable {D E F G : Based} {R : Type} [Ring R] {n m : ℕ}

namespace Red

theorem by_homeo (e : D.carrier ≃ₜ E.carrier) (v : Red E R n) (hv : Strong v.co) :
    Strong (pull e v.co) := by
  apply Strong.of_pull (f := e.symm) _ e.symm.continuous (v.closed.pull e.continuous)
  rw [pull_pull,show (e ∘ e.symm) = id from funext e.apply_symm_apply,pull_id]
  exact hv

variable [CompactSpace E.carrier] [T2Space E.carrier]
  [CompactSpace D.carrier] [T2Space D.carrier]

omit [CompactSpace D.carrier] [T2Space D.carrier] in
def sus_trace (f : D.Map E) (v : Red E R n) :
    Trace D.meridian (pull f.f v.co) (pull (Based.susMap f).f v.sus.co) where
  ends x := (D.meridian_base 1 x (.inr (.inl rfl))).trans (D.meridian_base 0 x (.inl rfl)).symm
  primitive := ramp (pull f.f v.co)
  based := (ramp_nil _).trans v.base.nil
  cob := by
    have e := v.sus_pull.pull ((continuous_id (X := I)).prodMap f.f.continuous)
    change Null (pull (Prod.map id f.f) (pull E.meridian v.sus.co) -
      pull (Prod.map (id : I → I) f.f) (rise v.co)) at e
    rw [rise_pull,pull_pull] at e
    rw [pull_pull]
    exact e
  edge := by rw [endDiff,ramp_zero (u := pull f.f v.co) v.base.nil,ramp_one,sub_zero]

omit [T2Space D.carrier] in
theorem sus_detect (f : D.Map E) (v : Red E R n) (h : Strong (pull f.f v.co)) :
    Strong (pull (Based.susMap f).f v.sus.co) :=
  h.of_trace (sus_trace f v) (v.sus.closed.pull (Based.susMap f).f.continuous)

def susp (v : Red E R n) : (k : ℕ) → Red (E.susp k) R (n+k)
  | 0 => v
  | k+1 => by
    letI := E.susp_compact k
    letI := E.susp_t2 k
    exact (susp v k).sus

omit [CompactSpace D.carrier] [T2Space D.carrier] in
theorem susp_strong (v : Red E R n) (h : Strong v.co) (k : ℕ) :
    Strong (v.susp k).co := by
  induction k with
  | zero => exact h
  | succ k ih =>
    letI := E.susp_compact k
    letI := E.susp_t2 k
    exact (v.susp k).sus_strong ih

omit [T2Space D.carrier] in
theorem susp_detect (f : D.Map E) (v : Red E R n) (h : Strong (pull f.f v.co)) (k : ℕ) :
    Strong (pull (Based.suspMap f k).f (v.susp k).co) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    letI := E.susp_compact k
    letI := E.susp_t2 k
    letI := D.susp_compact k
    exact sus_detect (Based.suspMap f k) (v.susp k) ih

variable [CompactSpace G.carrier] [T2Space G.carrier] [CompactSpace F.carrier]

omit [CompactSpace D.carrier] [T2Space D.carrier] in
theorem smash_detect (f : D.Map E) (g : F.Map G)
    (p : (D.smash F).Map (E.smash G))
    (h : ∀ x y, p.f (D.pair F (x,y)) = E.pair G (f.f x,g.f y))
    (u : Red E R n) (v : Red G R m)
    (hf : Strong (pull f.f u.co)) (hg : Strong (pull g.f v.co)) :
    Strong (pull p.f (u.smash v).co) := by
  have hc := (u.smash_pull v).pull (f.f.continuous.prodMap g.f.continuous)
  change Null (pull (Prod.map f.f g.f) (pull (E.pair G) (u.smash v).co) -
      pull (Prod.map f.f g.f) (cross u.co v.co)) at hc
  rw [cross_pull,pull_pull] at hc
  have eq : (E.pair G ∘ Prod.map f.f g.f) = p.f ∘ D.pair F :=
    funext fun x => (h x.1 x.2).symm
  rw [eq,← pull_pull] at hc
  exact ((hf.times hg).of_null hc).of_pull (D.pair F).continuous
    ((u.smash v).closed.pull p.f.continuous)

end Red
end Barratt.AS

end

/-! A nonzero class of the stated degree on every compact cubical sphere
with a good chart, over any nontrivial coefficient ring. -/
noncomputable section
namespace Barratt.AS
open CubeMap
open scoped unitInterval

attribute [local instance] two_compact two_t2

def loop2 : Rep Unit two.sus := by
  refine ⟨⟨fun y => two.meridian (y (), (1:Fin 2)),by fun_prop⟩,?_⟩
  rintro y ⟨⟨⟩,h⟩
  exact two.meridian_base _ _ (h.imp_right Or.inl)

theorem loop2_good : Chart.Good loop2 := by
  have he : (show two.carrier from (1:Fin 2)) ≠ two.pt := by change (1:Fin 2) ≠ 0; decide
  refine ⟨?_,?_,?_⟩
  · intro z
    refine Quot.inductionOn z ?_
    rintro ⟨t,a⟩
    change ∃ y : Unit → I, two.meridian (y (), (1:Fin 2)) = two.meridian (t,a)
    have h : a = two.pt ∨ a = (1:Fin 2) := by
      change (show Fin 2 from a) = 0 ∨ (show Fin 2 from a) = 1
      have hh := (show Fin 2 from a).isLt
      omega
    rcases h with rfl|rfl
    · exact ⟨fun _ => 0,(two.meridian_base _ _ (.inl rfl)).trans
        (two.meridian_base _ _ (.inr (.inr rfl))).symm⟩
    · exact ⟨fun _ => t,rfl⟩
  · intro y
    change two.meridian (y (), (1:Fin 2)) = two.sus.pt ↔ _
    rw [Based.meridian_eq_base_iff]
    exact ⟨fun h => ⟨(),h.imp_right (fun k => k.resolve_right he)⟩,
      fun h => by obtain ⟨⟨⟩,h⟩ := h; exact h.imp_right Or.inl⟩
  · intro y z h hn
    have e := ((sus_collapse two).off (y (), (1:Fin 2)) (z (), (1:Fin 2)) h).resolve_left hn
    funext j
    cases j
    exact congrArg Prod.fst e

theorem homeo_pt {D : Based} [T2Space D.carrier] {N : Type} [Nonempty N]
    (g : Rep N D) (hg : Chart.Good g) :
    Chart.homeo g hg (sphere N).pt = D.pt := (descend g).base

variable {N : Type} [Fintype N] [Nonempty N] {D E : Based}
  [T2Space D.carrier] [T2Space E.carrier]

def charts {M : Type} [Fintype M] (e : N ≃ M) {g : Rep N D} (hg : Chart.Good g)
    {k : Rep M E} (hk : Chart.Good k) : D.carrier ≃ₜ E.carrier := by
  letI : Nonempty M := Nonempty.map e inferInstance
  exact (Chart.homeo _ (Chart.reindex_good e g hg)).symm.trans (Chart.homeo k hk)

omit [Fintype N] in
theorem charts_base {M : Type} [Fintype M] (e : N ≃ M) {g : Rep N D} (hg : Chart.Good g)
    {k : Rep M E} (hk : Chart.Good k) : charts e hg hk D.pt = E.pt := by
  letI : Nonempty M := Nonempty.map e inferInstance
  let a := Chart.homeo _ (Chart.reindex_good e g hg)
  have he : a (sphere M).pt = D.pt := homeo_pt _ _
  change Chart.homeo k hk (a.symm D.pt) = E.pt
  rw [← he,a.symm_apply_apply,homeo_pt]

theorem sphere_class (R : Type) [Ring R] [Nontrivial R] {n : ℕ}
    (size : Fintype.card N = n+1) {g : Rep N D} (hg : Chart.Good g) :
    ∃ u : Red D R (n+1), Strong u.co := by
  letI := two.sus_compact
  letI := two.sus_t2
  letI := two.sus.susp_t2 n
  let e : N ≃ Fin n ⊕ Unit := Fintype.equivOfCardEq (by simp [size])
  let h := Chart.susp_good n _ loop2_good
  let p := charts e hg h
  let a : D.Map (two.sus.susp n) := ⟨⟨p,p.continuous⟩,charts_base e hg h⟩
  let u := (generator R).sus
  have hs : Strong u.co := (generator R).sus_strong generator_strong
  have hn : ∃ v : Red D R (1+n), Strong v.co := by
    refine ⟨Red.pre a (u.susp n),?_⟩
    exact Red.by_homeo (D := D) p _ (u.susp_strong hs n)
  rwa [Nat.add_comm n]

end Barratt.AS

end
