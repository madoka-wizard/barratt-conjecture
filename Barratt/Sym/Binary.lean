import Barratt.Sym.Unit

/-! Exactness for one adjunction. In the previous complex the
kernel of passage to the next complex consists of multiples of x. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T P U : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {u v w : Row L S} {x y : Op S}

namespace DG
variable {M : DG L S} (A : Datum S d)

theorem Z.low (h : M.Z n u) : (M.more A).Z n (join d u 0) :=
  ⟨h.1.join (Sized.zero _ _ _),by rw [more_low,h.2,join_zero]⟩
theorem Bd.low (h : M.Bd n u) : (M.more A).Bd n (join d u 0) := by
  obtain ⟨v,hv,rfl⟩ := h
  exact ⟨_,hv.join (Sized.zero _ _ _),M.more_low _ _⟩

theorem Z.shift (h : M.Z (n-k) u) (g : Cycle k x) : M.Z n (Sym.rt u x) := by
  by_cases e : k ≤ n
  · have a := h.rt g.dim g.closed
    rwa [Nat.sub_add_cancel e] at a
  · rw [show u = 0 from Sized.vanish (by
          have t := h.1; rwa [Nat.sub_eq_zero_of_le (by omega : n ≤ k)] at t),zero_rt]
    exact Z.zero _ _

theorem Bd.shift (h : M.Bd (n-k) u) (g : Cycle k x) : M.Bd n (Sym.rt u x) := by
  by_cases e : k ≤ n
  · have a := h.rt g.dim g.closed
    rwa [Nat.sub_add_cancel e] at a
  · rw [show u = 0 from Sized.vanish (by
          have t := h.closed.1; rwa [Nat.sub_eq_zero_of_le (by omega : n ≤ k)] at t),zero_rt]
    exact Bd.zero _ _

theorem Sized_shift (h : Sized (n-d) u) : Sized n (ht u A.x) := by
  by_cases e : d ≤ n
  · have g := h.ht A.dim; rwa [Nat.sub_add_cancel e] at g
  · rw [show u = 0 from Sized.vanish (by rwa [Nat.sub_eq_zero_of_le (by omega : n ≤ d)] at h),
      zero_ht]; exact Sized.zero _ _ _

theorem unjoin (A : Datum S d) (h : (M.more A).Bd n (join d u 0)) :
    ∃ v, M.Z (n-(d+1)) v ∧ M.Bd n (u + rt v A.x) := by
  obtain ⟨z,hz,ez⟩ := h
  have g : M.D (hi z) = 0 := congrArg hi ez
  have l : M.D (lo z) + M.action A.x (hi z) = u := congrArg lo ez
  have t := hz.hi
  rw [show n-1-d = n-(d+1) by omega] at t
  refine ⟨hi z,⟨t,g⟩,lo z + ht (hi z) A.x,hz.lo.add (Sized_shift A hz.hi),?_⟩
  rw [M.add,← l,M.action_cycle g]
  funext a i x; simp only [Pi.add_apply]; grind

theorem into (A : Datum S d) (h : M.Z (n-(d+1)) v) (g : M.Bd n (u+rt v A.x)) :
    (M.more A).Bd n (join d u 0) := by
  obtain ⟨w,hw,ew⟩ := g
  have t : Sized (n-1-d) v := by rw [show n-1-d=n-(d+1) by omega]; exact h.1
  refine ⟨join d (w + ht v A.x) v,(hw.add (Sized_shift A t)).join t,?_⟩
  rw [more_D,lo_join,hi_join,M.add,ew,M.action_cycle h.2,h.2]
  rw [add_assoc u,add_assoc u,row_cancel,add_zero]

theorem high_exact {c : List (Letter S)} {e : UnitMap M}
    (b : (e.more A).Basis c (n-1)) (h : M.Z (n-(d+1)) v) (g : M.Bd n (rt v A.x)) :
    M.Bd (n-(d+1)) v := by
  obtain ⟨w,hw,ew⟩ := g
  have t : Sized (n-1-d) v := by rw [show n-1-d=n-(d+1) by omega]; exact h.1
  have z : (M.more A).Z (n-1) (join d (w+ht v A.x) v) := by
    refine ⟨(hw.add (Sized_shift A t)).join t,?_⟩
    rw [more_D,lo_join,hi_join,M.add,ew,M.action_cycle h.2,h.2,row_cancel,join_zero]
  obtain ⟨q,_,u,hu,eu⟩ := b.span z
  have f : M.D (hi u) = v + 0 := congrArg hi eu
  rw [add_zero] at f
  refine ⟨hi u,?_,f⟩
  rw [show n-(d+1)-1=n-1-1-d by omega]; exact hu.hi

end DG

end Barratt.Sym

end

/-! Division by a transgressed class. The possible remainders
are represented by the basis after adjoining its primitive. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T P U : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {u v w : Row L S} {x y : Op S}

namespace UnitMap
variable {M : DG L S} {e : UnitMap M} {l : List (Letter S)} {a : Letter S}
open Letter

structure Regular (e : UnitMap M) (l : List (Letter S)) (a : Letter S) (n : ℕ) : Prop where
  span : ∀ {u}, M.Z n u → ∃ c v, Mono l n c ∧ M.Z (n-a.wt) v ∧
    M.Bd n (u + e.top l c + rt v a.op)
  free : ∀ {c v}, Mono l n c → M.Z (n-a.wt) v →
    M.Bd n (e.top l c + rt v a.op) → c = 0 ∧ M.Bd (n-a.wt) v

def Each (e : UnitMap M) (l : List (Letter S)) (a : Letter S) (k : ℕ) :=
  ∀ n, n ≤ k → e.Regular l a n

theorem regular_of_more {A : Datum S d} (hw : a.wt = d+1) (hx : a.op = A.x)
    (b : (e.more A).Basis l n) (b' : (e.more A).Basis l (n-1)) :
    e.Regular l a n := by
  constructor
  · intro u hu
    obtain ⟨c,hc,g⟩ := b.span (hu.low A)
    have t : (M.more A).Bd n (join d (u+e.top l c) 0) := by
      rw [← zero_add (0 : Row L S),join_add]
      exact g
    obtain ⟨v,hv,gv⟩ := DG.unjoin A t
    rw [hw,hx]
    exact ⟨c,v,hc,hv,gv⟩
  · intro c v hc hv gv
    rw [hw] at hv
    rw [hx] at gv
    have q := b.free hc (DG.into A hv gv)
    rw [q,top_zero,zero_add] at gv
    rw [hw]
    exact ⟨q,DG.high_exact A b' hv gv⟩

theorem Regular.done (h : e.Regular l a n) (g : n ≤ a.wt) : e.Basis l n where
  span p := by
    obtain ⟨c,v,hc,hv,r⟩ := h.span p
    have z := hv.1
    rw [Nat.sub_eq_zero_of_le g] at z
    rw [z.vanish,zero_rt,add_zero] at r
    exact ⟨c,hc,r⟩
  free hc p :=
    (h.free hc (DG.Z.zero _ _) (by rw [zero_rt,add_zero]; exact p)).1

end UnitMap

end Barratt.Sym

end

/-! Division by a class twice is division by its square.
The second remainder supplies one more binary digit. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T P U : Obj} {X Y : Type} {L : Shape} {k d n m : ℕ}
variable {u v w : Row L S} {x y : Op S}

namespace UnitMap
variable {M : DG L S} {e : UnitMap M} {l : List (Letter S)} {a : Letter S}
open Letter

theorem Regular.double (h : e.Regular l a n) (g : e.Regular l a (n-a.wt)) :
    e.Regular (a::l) a.twice n := by
  constructor
  · intro u hu
    obtain ⟨c,v,hc,hv,ec⟩ := h.span hu
    obtain ⟨b,w,hb,hw,eb⟩ := g.span hv
    have q := ec.add (eb.shift (n := n) a.cycle)
    rw [rt_add,rt_add,rt_assoc] at q
    refine ⟨pair a c b,w,hc.pair hb,?_,?_⟩
    · rw [show n-a.twice.wt = n-a.wt-a.wt by change n-(a.wt+a.wt) = _; omega]
      exact hw
    · rw [top_cons]
      change M.Bd n (u + (e.top l c + rt (e.top l b) a.op) + rt w (mult 0 a.op a.op))
      have eq : u + (e.top l c + rt (e.top l b) a.op) + rt w (mult 0 a.op a.op) =
          u + e.top l c + rt v a.op +
            (rt v a.op + rt (e.top l b) a.op + rt w (mult 0 a.op a.op)) := by
        funext i j x; simp only [Pi.add_apply]; grind
      rw [eq]; exact q
  · intro z w hz hw r
    rw [show n-a.twice.wt = n-a.wt-a.wt by change n-(a.wt+a.wt) = _; omega] at hw ⊢
    rw [top_cons] at r
    change M.Bd n (e.top l (low z) + rt (e.top l (high z)) a.op +
        rt w (mult 0 a.op a.op)) at r
    rw [add_assoc,← rt_assoc,← rt_add] at r
    obtain ⟨e₁,p⟩ := h.free hz.low ((e.top_closed hz.high).add (hw.shift a.cycle)) r
    obtain ⟨e₂,t⟩ := g.free hz.high hw p
    exact ⟨coord_ext e₁ e₂,t⟩

theorem Each.double (h : e.Each l a k) : e.Each (a::l) a.twice k :=
  fun i hi => (h i hi).double (h _ (by omega))

end UnitMap

namespace Letter

def powers : Letter S → ℕ → List (Letter S) → List (Letter S)
  | _, 0, l => l
  | a, i+1, l => powers a.twice i (a::l)

end Letter
namespace UnitMap
variable {M : DG L S} {e : UnitMap M} {l : List (Letter S)} {a : Letter S}
open Letter

theorem Each.powers (h : e.Each l a k) (p : 0 < a.wt) (r : ℕ) (g : k ≤ a.wt+r) :
    e.Through (Letter.powers a r l) k := by
  induction r generalizing l a with
  | zero =>
    exact fun _ hi => (h _ hi).done (by omega)
  | succ r ih =>
    rw [Letter.powers]
    apply ih h.double
    · change 0 < a.wt+a.wt; omega
    · change k ≤ a.wt+a.wt+r; omega

end UnitMap

end Barratt.Sym

end
