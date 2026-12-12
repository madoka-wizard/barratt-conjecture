import Barratt.Sym.Mixed.Ind

/-! The mapping cone of one evaluation, in the range below three
times the bottom dimension. Ordered products with zero lower coordinate span. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Cech
variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r : ℕ}

variable {p q : ℕ} {x : Op S} {y : Op (L S)} {v : Op (nerve S 1)}
variable (a : Law S) (f : FiniteType (L S)) (c : Starts (L S) d) (s : Onto S)

theorem tensor_axis {z : Op (nerve S 2)} (g : Normal z) :
    rest (axis _ _) (rest (double a) z) = 0 := by
  apply op_ext
  intro X u
  rw [eval_rest,eval_rest,eval_zero]
  apply g 1 (by decide) _ (by decide)
  change (((double a).app ((axis _ _).app u)).1 1) = ((double a).app ((axis _ _).app u)).1 2
  rw [double_one,double_two]
  exact congrArg Subtype.val (a.onL.unitR u).symm

theorem tensor_other {z : Op (nerve S 2)} (g : Normal z) :
    rest (other _ _) (rest (double a) z) = 0 := by
  apply op_ext
  intro X u
  rw [eval_rest,eval_rest,eval_zero]
  apply g 0 (by decide) _ (by decide)
  change (((double a).app ((other _ _).app u)).1 0) = ((double a).app ((other _ _).app u)).1 1
  rw [double_zero,double_one]; rfl

include a f c s in
theorem decompose (h : Cycle (r+2) x) (g : Degree r y) (b : Reduced y)
    (e : flow x = diff y) (l : r < 3*d) (R : Op S → Prop)
    (hz : R 0) (ha : ∀ u v, R u → R v → R (u+v))
    (hc : ∀ p q, d ≤ p → d ≤ q → p+q = r → ∀ u v, Cycle (p+1) u → Cycle (q+1) v →
      R (mult 0 u v)) :
    ∃ t w, R t ∧ Cycle (r+2) t ∧ flow t = 0 ∧ Degree (r+1) w ∧ Reduced w ∧
      diff w = x+t ∧ cls y = cls (flow w) := by
  obtain ⟨v,hv⟩ := lift_pair a f h g b e
  let A := fun z => ∃ t u, R t ∧ Cycle (r+2) t ∧ flow t = 0 ∧ Lift r t 0 u ∧ obstruction a u = z
  have E : A (obstruction a v) := by
    apply mixed_induction (clean_L S) (clean_L S) f c c (hv.cycle.rest (double a))
      (tensor_axis a hv.norm.alt) (by rw [tensor_other a hv.norm.alt,map_zero])
    · exact ⟨0,0,hz,Cycle.zero _ _,flow_zero,⟨Degree.zero _ _,by intro _ _ _ _ _ _; rfl,
        by rw [diff_zero,climb,rise_zero,rest_zero,alt_zero],rest_zero _⟩,
        by rw [obstruction,alt_zero,rest_zero,map_zero]⟩
    · rintro _ _ ⟨u,u',hu,cu,fu,hu',rfl⟩ ⟨w,w',hw,cw,fw,hw',rfl⟩
      exact ⟨_,_,ha _ _ hu hw,cu.add cw,by rw [flow_add,fu,fw,zero_add],
        by simpa only [add_zero] using hu'.add hw',obstruction_add a _ _⟩
    · intro p q hp hq he u w hu hw
      obtain ⟨U,hU,eU⟩ := flow_surj a f c s hu (by omega)
      obtain ⟨W,hW,eW⟩ := flow_surj a f c s hw (by omega)
      refine ⟨_,top W U,hc q p hq hp (by omega) _ _ hW hU,?_,flow_cup hW.dim hU.red,?_,?_⟩
      · rw [show r+2 = q+1+(p+1) by omega]; exact hW.prod hU
      · rw [show r = q+p by omega]; exact top_lift hW hU
      · rw [obstruction_cup a f c hW hU (by omega)]
        exact (hu.change_cross (clean_L S) (clean_L S) hU.flow hw hW.flow eU eW).symm
  obtain ⟨t,u,ht,ct,ft,gu,eu⟩ := E
  have H : Lift r (x+t) y (v+u) := by simpa only [add_zero] using hv.add gu
  obtain ⟨w,hw,rw,dw,ew⟩ := inject a f c s (h.add ct) H l
    (by rw [obstruction_add,eu,add_self])
  exact ⟨_,_,ht,ct,ft,hw,rw,dw,ew⟩

end Cech

end Barratt.Sym
