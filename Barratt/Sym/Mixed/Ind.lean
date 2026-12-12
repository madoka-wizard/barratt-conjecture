import Barratt.Sym.Cech.Cup

/-! Induction on mixed classes and primitivity of suspensions. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

variable {u : Op S} {v : Op T}

theorem Cycle.cross (h : Cycle p u) (g : Cycle q v) : Cycle (p+q) (Sym.cross u v) :=
  (h.rest _).prod (g.rest _)

theorem mixed_induction (cs : Table.Clean S) (ct : Table.Clean T) (ft : FiniteType T)
    (a : Starts S d) (b : Starts T k) {z : Op (prod S T)} (h : Cycle r z)
    (g : rest (axis S T) z = 0) (e : cls (rest (other S T) z) = 0)
    (R : Classes (prod S T) → Prop) (hz : R 0)
    (ha : ∀ x y, R x → R y → R (x+y))
    (hc : ∀ p q, d ≤ p → k ≤ q → p+q = r → ∀ u v, Cycle p u → Cycle q v →
      R (cls (cross u v))) : R (cls z) := by
  obtain ⟨ι,_,⟨t⟩⟩ := ft.table r
  obtain ⟨w,hw,gw,rw,ew⟩ := t.mixed ct (le_refl r) h g e
  rw [ew,Table.pack,map_sum]
  apply Finset.sum_induction _ R (fun x y hx hy => ha x y hx hy) hz
  intro i _
  rcases (hw i).cases with hx|⟨j,hj,h'⟩
  · rw [hx,zero_cross,map_zero]; exact hz
  have y : Cycle j (w i) := ⟨h',rw i,gw i⟩
  by_cases q : j < d
  · rw [Table.cross_boundary cs y (t.cycle i) (a q y)]; exact hz
  exact hc j _ (by omega) (t.weight b i) (by omega) _ _ y (t.cycle i)

def flowLinear (S : Obj) := (res (loopIn S)).comp (sigma S)

theorem flow_cls (h : Reduced u) : flowLinear S (cls u) = cls (flow u) := by
  rw [flowLinear,LinearMap.comp_apply,sigma_cls h]; rfl

def loopsPair (S T : Obj) : Map (prod (L S) (L T)) (L (prod S T)) where
  app x := ⟨⟨(x.1.1.1,x.2.1.1),Prod.ext x.1.1.2 x.2.1.2⟩,Prod.ext x.1.2 x.2.2⟩
  base := rfl
  natural _ _ := rfl

theorem Law.flow_cop (a : Law S) (u : Op S) :
    a.onL.cop (flow u) = rest (loopsPair S S) (flow (a.cop u)) := by
  simp only [Law.cop,flow_add,flow_rest,rest_add]; rfl

theorem Law.cop_flow (a : Law S) (cs : Table.Clean S) (fs : FiniteType S)
    (g : Starts S d) (pd : 0 < d) (h : Cycle r u) : cls (a.onL.cop (flow u)) = 0 := by
  rw [a.flow_cop,← res_cls,← flow_cls (a.cop_cycle h).red]
  suffices flowLinear (prod S S) (cls (a.cop u)) = 0 by rw [this,map_zero]
  apply mixed_induction cs cs fs g g (a.cop_cycle h) (a.cop_axis h.red)
    (by rw [a.cop_other h.red,map_zero]) (fun x => flowLinear _ x = 0) (map_zero _)
    (fun x y hx hy => by rw [map_add,hx,hy,zero_add])
  intro p q hp _ _ x y hx hy
  cases p with
  | zero => omega
  | succ p =>
    rw [flow_cls (hx.cross hy).red,cross,flow_cup (hx.dim.rest _) (hy.red.rest _),map_zero]

end Barratt.Sym
