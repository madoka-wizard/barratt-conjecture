import Barratt.AS.Bock.Smash

/-! Integral orientations whose reductions detect the actual cells. -/
noncomputable section
namespace Barratt.AS
open CubeMap UpperSlot HopfCone UpperSphere

attribute [local instance] two_compact two_t2 four_compact four_t2 seven_compact seven_t2
  circle_compact circle_t2 HP2_compact HP2_t2 upper_compact upper_t2 based_nonempty
  Based.sus_compact Based.sus_t2 Based.susp_compact Based.susp_t2

variable {R : Type} [Ring R] {D : Based} {n : ℕ}

theorem sus_coeff_strong [CompactSpace D.carrier] [T2Space D.carrier] (a : Red D ℤ n)
    (h : Strong (coeff (red R) a.co)) : Strong (coeff (red R) a.sus.co) :=
  ((Red.change (red R) a).sus_strong h).of_null (Red.change_sus (red R) a)

theorem susp_coeff_strong [CompactSpace D.carrier] [T2Space D.carrier] (a : Red D ℤ n)
    (h : Strong (coeff (red R) a.co)) (k : ℕ) :
    Strong (coeff (red R) (a.susp k).co) := by
  induction k with
  | zero => exact h
  | succ k ih => exact sus_coeff_strong (a.susp k) ih

theorem integral_sphere (R : Type) [Ring R] [Nontrivial R] {N : Type} [Fintype N]
    [Nonempty N] [T2Space D.carrier] (size : Fintype.card N = n+1)
    {g : Rep N D} (hg : Chart.Good g) :
    ∃ a : Red D ℤ (n+1), Strong (coeff (red R) a.co) := by
  let e : N ≃ Fin n ⊕ Unit := Fintype.equivOfCardEq (by simp [size])
  let h := Chart.susp_good n _ loop2_good
  let p := charts e hg h
  let a : D.Map (two.sus.susp n) := ⟨⟨p,p.continuous⟩,charts_base e hg h⟩
  let u := (generator ℤ).sus
  have he : coeff (red R) (generator ℤ).co = (generator R).co := by
    funext l
    change (red R) (vertex (pick ℤ) l) = vertex (pick R) l
    rcases l with _|⟨x,_|⟨y,l⟩⟩ <;> simp [vertex,pick,apply_ite]
  have hs : Strong (coeff (red R) u.co) :=
    sus_coeff_strong _ (by rw [he]; exact generator_strong)
  rw [Nat.add_comm n]
  exact ⟨Red.pre a (u.susp n), Red.by_homeo (D := D) p (Red.change (red R) (u.susp n))
    (susp_coeff_strong _ hs n)⟩

theorem low_extend (u : Red CellMap.S4 ℤ 4) :
    ∃ v : Red HP2 ℤ 4, pull CellMap.low.f v.co = u.co := by
  have he := seven_vanish ℤ _ (u.dim.pull attaching.f) (u.closed.pull attaching.f.continuous)
  obtain ⟨w,hw,hc⟩ := he.primitive (u.dim.pull attaching.f)
  have hz : w [] = 0 := hw [] (by decide)
  let c := Cone.extend hopfData u w
  have hb : Germ (HopfCell.homeo.symm HP2.pt) c := by
    have e : HopfCell.homeo.symm HP2.pt = Cone.lower (L := CellMap.S4) (K := CellMap.S7) HopfCell.Rel CellMap.S4.pt :=
      HopfCell.homeo.symm_apply_apply (Cone.lower (L := CellMap.S4) (K := CellMap.S7) HopfCell.Rel CellMap.S4.pt)
    rw [e]
    exact Cone.extend_base _ _ _ hz
  let v : Red HP2 ℤ 4 :=
    ⟨pull HopfCell.homeo.symm c,(Cone.extend_len hopfData u w hw).pull _,
      (Cone.extend_closed hopfData u w hc).pull HopfCell.homeo.symm.continuous,
      hb.pull HopfCell.homeo.symm.continuous.continuousAt⟩
  refine ⟨v,?_⟩
  have e : HopfCell.homeo.symm ∘ CellMap.low.f = Cone.lower (L := CellMap.S4) (K := CellMap.S7) HopfCell.Rel :=
    funext fun x => HopfCell.homeo.symm_apply_apply (Cone.lower (L := CellMap.S4) (K := CellMap.S7) HopfCell.Rel x)
  change pull CellMap.low.f (pull HopfCell.homeo.symm (Cone.extend hopfData u w)) = _
  rw [pull_pull,e,Cone.extend_lower _ _ _ hz]

theorem integral_hp (R : Type) [Ring R] [Nontrivial R] :
    ∃ a : Red HP2 ℤ 4, Strong (pull CellMap.low.f (coeff (red R) a.co)) := by
  obtain ⟨u,hu⟩ := integral_sphere R (D := CellMap.S4) (n := 3) (by simp) Chart.four_good
  obtain ⟨a,ha⟩ := low_extend u
  exact ⟨a,by rw [← coeff_pull,ha]; exact hu⟩

theorem integral_upper (R : Type) [Ring R] [Nontrivial R] :
    ∃ v : Red U ℤ 8, Strong (pull CellMap.high.f (coeff (red R) v.co)) := by
  letI : CompactSpace S7 := seven_compact
  letI : CompactSpace UpperSphere.Space := Quot.compactSpace
  obtain ⟨u,hu⟩ := integral_sphere R (D := CellMap.S7) (n := 6) (by simp) Chart.seven_good
  let v := Red.pre sectionMap u.sus
  let m := Red.change (red R) v
  have he : sectionMap.f ∘ homeo = reduce :=
    funext fun x => congrArg reduce (homeo.symm_apply_apply x)
  have hc : Strong (pull homeo m.co) := by
    change Strong (pull homeo (pull sectionMap.f (coeff (red R) u.sus.co)))
    rw [pull_pull,he]
    have h := hu.of_trace (upper_trace (Red.change (red R) u))
      ((Red.change (red R) u).sus.closed.pull reduce.continuous)
    have e := (Red.change_sus (red R) u).pull reduce.continuous
    rw [pull_sub] at e
    exact h.of_null e
  have hd := Strong.of_homotopy m.closed hc high_homotopic.homotopic.symm
  change Strong (pull (CellMap.high.f ∘ reduce) m.co) at hd
  rw [← pull_pull] at hd
  exact ⟨v,hd.of_pull reduce.continuous (m.closed.pull CellMap.high.f.continuous)⟩

end Barratt.AS

end

/-! A choice of the letters compatible with integral lifts. The
pinched generator is the suspension of the restriction of the
lower cochain, with the specified orientation. -/
noncomputable section
namespace Barratt.AS
open UpperSlot
attribute [local instance] circle_compact circle_t2 Moore2_compact Moore2_t2
  HP2_compact HP2_t2 upper_compact upper_t2 Based.sus_compact Based.sus_t2
  Based.smash_compact Based.smash_t2

variable {R : Type} [Ring R]

theorem Red.sus_congr {D : Based} [CompactSpace D.carrier] [T2Space D.carrier] {n : ℕ}
    (a b : Red D R n) (h : Null (a.co - b.co)) : Null (a.sus.co - b.sus.co) := by
  apply (sus_collapse D).null_of_pull (a.sus.base.sub b.sus.base)
  rw [pull_sub]
  have e := rise_null h
  rw [rise_sub] at e
  exact a.sus_pull.chain (e.chain b.sus_pull.flip)

def upMoore (j : Red Moore2 R 1) : Red Moore2 R 2 :=
  Red.pre pinchMoore (Red.pre bottom j).sus

def IntegrallyClosed {D : Based} {n : ℕ} (a : Red D R n) :=
  ∃ b : Red D ℤ n, Null (coeff (red R) b.co - a.co)

theorem IntegrallyClosed.zero {D : Based} {n : ℕ} {a : Red D R n} (h : IntegrallyClosed a) :
    Bock D a.co 0 := by
  obtain ⟨b,hb⟩ := h
  exact (Bock.integral b).congr hb (Null.myself _)

theorem IntegrallyClosed.pre {D E : Based} {n : ℕ} {a : Red D R n}
    (h : IntegrallyClosed a) (f : E.Map D) : IntegrallyClosed (Red.pre f a) := by
  obtain ⟨b,hb⟩ := h
  exact ⟨Red.pre f b,by
    have e := hb.pull f.f.continuous
    rw [pull_sub] at e; exact e⟩

theorem IntegrallyClosed.sus {D : Based} [CompactSpace D.carrier] [T2Space D.carrier]
    {n : ℕ} {a : Red D R n} (h : IntegrallyClosed a) : IntegrallyClosed a.sus := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b.sus,(Red.change_sus (red R) b).chain (Red.sus_congr _ a hb)⟩

theorem IntegrallyClosed.smash {D E : Based}
    [CompactSpace D.carrier] [T2Space D.carrier] [CompactSpace E.carrier] [T2Space E.carrier]
    {n m : ℕ} {a : Red D R n} {b : Red E R m} (h : IntegrallyClosed a) (k : IntegrallyClosed b) :
    IntegrallyClosed (a.smash b) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  exact ⟨u.smash v,(Red.change_smash (red R) u v).chain (Red.smash_congr _ a _ b hu hv)⟩

theorem IntegrallyClosed.susp {D : Based} [CompactSpace D.carrier] [T2Space D.carrier]
    {n : ℕ} {a : Red D R n} (h : IntegrallyClosed a) (k : ℕ) : IntegrallyClosed (a.susp k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    letI := D.susp_compact k
    letI := D.susp_t2 k
    exact ih.sus

theorem integral_moore [Nontrivial R] (kill : ∀ a : R, 4 • a = 0) :
    ∃ j : Red Moore2 R 1, Strong (pull bottom.f j.co) ∧ IntegrallyClosed (Red.pre bottom j) ∧
      Bock Moore2 j.co (-(upMoore j).co) := by
  obtain ⟨i,hi⟩ := integral_sphere R (D := S1) (n := 0) (by simp) Chart.one_good
  obtain ⟨a,hl,ha,h₀,he⟩ := Moore.integral_lower i
  have hc : Closed (coeff (red R) a) := by
    have k := he.coeff (red R)
    rw [coeff_add,coeff_d,coeff_nsmul] at k
    have h (u : Co Moore2.carrier R) : 4 • u = 0 := funext fun _ => kill _
    rwa [h,add_zero] at k
  let j : Red Moore2 R 1 := ⟨coeff (red R) a,hl.coeff _,hc,ha.coeff _⟩
  have hb : Null ((Red.pre bottom j).co - (Red.change (red R) i).co) := by
    have k := h₀.coeff (red R)
    rw [coeff_sub,coeff_pull] at k
    exact k
  refine ⟨j,hi.of_null hb,⟨i,hb.flip⟩,a,-pull pinchMoore.f i.sus.co,ha,
    (Red.pre pinchMoore i.sus).base.neg,?_,Null.myself _,?_⟩
  · rw [smul_neg,sub_neg_eq_add]; exact he
  · have e := ((Red.change_sus (red R) i).chain
      (Red.sus_congr _ _ hb.flip)).pull pinchMoore.f.continuous
    rw [pull_sub] at e
    rw [coeff_neg,coeff_pull]
    exact e.neg_both

structure Oriented (R : Type) [Ring R] extends Letters R where
  lower : IntegrallyClosed (Red.pre bottom j)
  hp : IntegrallyClosed h
  cell : IntegrallyClosed p
  moore : Bock Moore2 j.co (-(upMoore j).co)

namespace Oriented

def make [Nontrivial R] (kill : ∀ a : R, 4 • a = 0) : Oriented R := by
  let b := integral_moore kill
  let v := integral_hp R
  let z := integral_upper R
  exact ⟨⟨b.choose,Red.change (red R) v.choose,Red.change (red R) z.choose,
    b.choose_spec.1,v.choose_spec,z.choose_spec⟩,b.choose_spec.2.1,⟨v.choose,Null.myself _⟩,
    ⟨z.choose,Null.myself _⟩,b.choose_spec.2.2⟩

def mod2 : Oriented (ZMod 2) := make (by decide)
def mod4 : Oriented (ZMod 4) := by
  letI : Nontrivial (ZMod 4) := ⟨⟨0,1,by decide⟩⟩
  exact make (by decide)

end Oriented
end Barratt.AS

end
