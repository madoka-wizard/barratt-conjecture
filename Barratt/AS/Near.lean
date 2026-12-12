import Barratt.AS.Prism
import Mathlib.Topology.Continuous

/-! Local vanishing near the diagonal, the Alexander–Spanier cocycle
condition and reduced coboundaries. -/
namespace Barratt.AS
open Filter Set Topology

variable {X Y R : Type} [AddCommGroup R]

def Van (S : Set X) (u : Co X R) := ∀ l, (∀ x ∈ l, x ∈ S) → u l = 0

variable {S T : Set X} {u v : Co X R}

theorem Van.mono (h : Van S u) (hst : T ⊆ S) : Van T u :=
  fun l hl => h l fun x hx => hst (hl x hx)

theorem Van.add (hu : Van S u) (hv : Van S v) : Van S (u + v) := by
  intro l hl
  simp [hu _ hl,hv _ hl]

theorem Van.sub (hu : Van S u) (hv : Van S v) : Van S (u - v) := by
  intro l hl
  simp [hu _ hl,hv _ hl]

theorem Van.neg (h : Van S u) : Van S (-u) := by intro l hl; simp [h _ hl]

theorem Van.d (h : Van S u) : Van S (AS.d u) := by
  intro l hl
  exact (d_congr (v := 0) (fun s hs => h s fun x hx => hl _ (hs x hx))).trans
    (by rw [d_zero]; rfl)

theorem Van.pull {v : Co Y R} {A : Set Y} {f : X → Y} (h : Van A v) (hf : MapsTo f S A) :
    Van S (AS.pull f v) := by
  intro l hl
  apply h
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact hf (hl _ hx)

theorem Van.prism {v : Co Y R} {A : Set Y} {f g : X → Y} (h : Van A v)
    (hf : MapsTo f S A) (hg : MapsTo g S A) : Van S (AS.prism f g v) :=
  fun _ hl => prism_vanish _ _ _ h (fun x hx => hf (hl x hx)) (fun x hx => hg (hl x hx))

variable [TopologicalSpace X] [TopologicalSpace Y]

def Germ (x : X) (u : Co X R) : Prop := ∃ S ∈ 𝓝 x, Van S u
def Null (u : Co X R) : Prop := ∀ x, Germ x u
def Closed (u : Co X R) : Prop := Null (d u)
def Exact (u : Co X R) : Prop := ∃ v, Null (u - d v)

variable {x : X}

theorem Germ.zero : Germ x (0 : Co X R) := ⟨univ,univ_mem,fun _ _ => rfl⟩

theorem Germ.add (hu : Germ x u) (hv : Germ x v) : Germ x (u+v) := by
  obtain ⟨S,hS,hs⟩ := hu
  obtain ⟨T,hT,ht⟩ := hv
  exact ⟨S ∩ T,inter_mem hS hT,(hs.mono inter_subset_left).add (ht.mono inter_subset_right)⟩

theorem Germ.sub (hu : Germ x u) (hv : Germ x v) : Germ x (u-v) := by
  obtain ⟨S,hS,hs⟩ := hu
  obtain ⟨T,hT,ht⟩ := hv
  exact ⟨S ∩ T,inter_mem hS hT,(hs.mono inter_subset_left).sub (ht.mono inter_subset_right)⟩

theorem Germ.neg (h : Germ x u) : Germ x (-u) := by
  obtain ⟨S,hS,hs⟩ := h
  exact ⟨S,hS,hs.neg⟩

theorem Germ.d (h : Germ x u) : Germ x (AS.d u) := by
  obtain ⟨S,hS,hs⟩ := h
  exact ⟨S,hS,hs.d⟩

theorem Germ.pull {f : X → Y} {v : Co Y R} (h : Germ (f x) v) (hf : ContinuousAt f x) :
    Germ x (AS.pull f v) := by
  obtain ⟨S,hS,hs⟩ := h
  exact ⟨f ⁻¹' S,hf hS,hs.pull (mapsTo_preimage _ _)⟩

theorem Null.zero : Null (0 : Co X R) := fun _ => Germ.zero
theorem Null.add (hu : Null u) (hv : Null v) : Null (u+v) := fun x => (hu x).add (hv x)
theorem Null.sub (hu : Null u) (hv : Null v) : Null (u-v) := fun x => (hu x).sub (hv x)
theorem Null.neg (h : Null u) : Null (-u) := fun x => (h x).neg
theorem Null.d (h : Null u) : Null (AS.d u) := fun x => (h x).d

theorem Null.pull {v : Co Y R} (h : Null v) {f : X → Y} (hf : Continuous f) :
    Null (AS.pull f v) := fun _ => (h _).pull hf.continuousAt

theorem Null.exact (h : Null u) : Exact u := ⟨0, by simpa⟩
theorem Null.closed (h : Null u) : Closed u := h.d

theorem Closed.pull {v : Co Y R} (h : Closed v) {f : X → Y} (hf : Continuous f) :
    Closed (AS.pull f v) := by
  unfold Closed
  rw [d_pull]
  exact Null.pull h hf

theorem Closed.sub (hu : Closed u) (hv : Closed v) : Closed (u-v) := by
  unfold Closed
  rw [d_sub]
  exact Null.sub hu hv

theorem Exact.d (u : Co X R) : Exact (AS.d u) := ⟨u,by rw [sub_self]; exact Null.zero⟩
theorem Exact.zero : Exact (0 : Co X R) := Null.zero.exact

theorem Exact.closed (h : Exact u) : Closed u := by
  obtain ⟨v,hv⟩ := h
  have he := hv.d
  rw [d_sub,d_d,sub_zero] at he
  exact he

theorem Exact.add (hu : Exact u) (hv : Exact v) : Exact (u+v) := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  refine ⟨a+b,?_⟩
  rw [d_add,show u + v - (AS.d a + AS.d b) = (u - AS.d a) + (v - AS.d b) by abel]
  exact ha.add hb

theorem Exact.sub (hu : Exact u) (hv : Exact v) : Exact (u-v) := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  refine ⟨a-b,?_⟩
  rw [d_sub,show u - v - (AS.d a - AS.d b) = (u - AS.d a) - (v - AS.d b) by abel]
  exact ha.sub hb

theorem Exact.neg (h : Exact u) : Exact (-u) := by
  simpa only [zero_sub] using Exact.zero.sub h

theorem Exact.pull {v : Co Y R} (h : Exact v) {f : X → Y} (hf : Continuous f) :
    Exact (AS.pull f v) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨AS.pull f a,by rw [d_pull]; exact ha.pull hf⟩

theorem Exact.iff_of_sub (h : Exact (u-v)) : Exact u ↔ Exact v :=
  ⟨fun hu => by simpa using hu.sub h,fun hv => by simpa using h.add hv⟩

end Barratt.AS
