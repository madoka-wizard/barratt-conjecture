import Barratt.Sym.Cech.Span
import Barratt.Sym.Isolated

/-! Iterated cohomology suspension through the pointed evaluation maps. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

variable {u v : Op S}

def slope (k : ℕ) (u : Op S) : Op (loops S k) := Cof.pull (epsilon S k) u

theorem slope_succ (k : ℕ) (u : Op S) : slope (k+1) u = slope k (flow u) := by
  change des (loops (L S) k) k (Sus.lower (rest (Sus.assemble
    ((epsilon (L S) k).then (loopIn S))) u)) = _
  rw [Sus.lower_adjunct,Sus.adjunct_assemble]; rfl

@[simp] theorem slope_zero (S : Obj) (k : ℕ) : slope k (0 : Op S) = 0 := by
  rw [slope,Cof.pull,rest_zero,des_zero]

theorem slope_add (k : ℕ) (u v : Op S) : slope k (u+v) = slope k u + slope k v := by
  rw [slope,Cof.pull,rest_add,des_add]; rfl

theorem slope_rest (k : ℕ) (f : Map T S) (u : Op S) :
    slope k (rest f u) = rest (within f k) (slope k u) := by
  rw [slope,Cof.pull,rest_rest,epsilon_nat,← rest_rest,des_map]; rfl

theorem Degree.slope (h : Degree (n+k) u) : Degree n (Sym.slope k u) :=
  des_dim (h.rest _)

theorem Reduced.slope (h : Reduced u) (k : ℕ) : Reduced (Sym.slope k u) :=
  des_red (h.rest _)

theorem Cycle.slope (h : Cycle (n+k) u) : Cycle n (Sym.slope k u) := Cof.pull_cycle h _

theorem Reduced.slope_diff (h : Reduced u) (k : ℕ) :
    Sym.slope k (Sym.diff u) = Sym.diff (Sym.slope k u) := by
  rw [Sym.slope,Cof.pull,rest_diff,des_diff (h.rest _)]; rfl

theorem slope_square (h : Degree (n+k) u) (g : Reduced u) (i : ℕ) :
    slope k (square (n+k) i u) = square n i (slope k u) := by
  rw [slope,Cof.pull,rest_square,des_square (h.rest _) (g.rest _)]; rfl

theorem slope_congr (hu : Reduced u) (hv : Reduced v) (e : cls u = cls v) (k : ℕ) :
    cls (slope k u) = cls (slope k v) := by
  obtain ⟨w,ew⟩ := eq_cls.mp e
  have E : diff (splitBase w) = u+v := by rw [diff_split,ew,(hu.add hv).splitBase]
  exact eq_cls.mpr ⟨slope k (splitBase w),by
    rw [← (split_red w).slope_diff,E,slope_add]⟩

theorem slope_cup (k : ℕ) (h : Degree (n+1) u) (g : Reduced v) :
    slope (k+1) (mult 0 u v) = 0 := by
  rw [slope_succ,flow_cup h g,slope_zero]; rfl

theorem slope_mult_zero (h : Degree p u) (a : Reduced u) (g : Degree q v) (b : Reduced v)
    (hp : k ≤ p) (hq : k ≤ q) (e : i < k) : slope k (mult i u v) = 0 := by
  induction k generalizing S i p q with
  | zero => omega
  | succ k ih =>
    cases p with
    | zero => omega
    | succ p =>
      cases q with
      | zero => omega
      | succ q =>
        cases i with
        | zero => exact slope_cup _ h b
        | succ i =>
          rw [slope_succ,flow_mult b]
          exact ih g.flow b.flow h.flow a.flow (by omega) (by omega) (by omega)

theorem slope_mult_last (a : Reduced u) (b : Reduced v) (k : ℕ) :
    slope k (mult k u v) = mult 0 (slope k u) (slope k v) ∨
    slope k (mult k u v) = mult 0 (slope k v) (slope k u) := by
  induction k generalizing S with
  | zero => exact Or.inl rfl
  | succ k ih =>
    simp only [slope_succ,flow_mult b]
    exact (ih b.flow a.flow).symm

end Barratt.Sym

end

/-! A connected tower of pointed path objects. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

structure Stages (S : Obj) (k d : ℕ) extends Stage S (d+k) where
  paths : ∀ j ≤ k, Cech.Onto (loops S j)

namespace Stages
def after (a : Stages S (k+1) d) : Stages (L S) k d where
  toStage := a.toStage.next (a.paths 1 (by omega))
  paths j h := a.paths (j+1) (by omega)

def bottom (a : Stages S k d) : Stage (loops S k) d := by
  induction k generalizing S with
  | zero => exact a.toStage
  | succ k ih => exact ih a.after

theorem single (a : Stages S (k+1) d) {y : Op (L S)}
    (h : Cycle r y) (l : r < 2*(d+k)) : ∃ b, Cycle (r+1) b ∧ cls y = cls (flow b) :=
  Cech.flow_surj a.law a.finite.L a.after.starts a.onto h l

theorem surj (a : Stages S k d) {y : Op (loops S k)}
    (h : Cycle r y) (l : r < 2*d) : ∃ b, Cycle (r+k) b ∧ cls y = cls (slope k b) := by
  induction k generalizing S with
  | zero => exact ⟨y,h,rfl⟩
  | succ k ih =>
    obtain ⟨z,hz,ez⟩ := ih a.after h
    obtain ⟨b,hb,eb⟩ := a.single hz (by omega)
    refine ⟨b,hb,?_⟩
    rw [slope_succ]; exact ez.trans (slope_congr hz.red hb.flow.red eb k)

theorem detect {u : Op S} (a : Stages S k d) (h : Cycle (r+1+k) u)
    (e : cls (slope k u) = 0) (l : r < 2*d) : cls u = 0 := by
  induction k generalizing S with
  | zero => exact e
  | succ k ih =>
    have H := h.flow
    have z : cls (flow u) = 0 := ih a.after H (by rw [slope_succ] at e; exact e)
    have h' : Cycle (r+k+2) u := by rw [show r+k+2 = r+1+(k+1) by omega]; exact h
    exact Cech.flow_detect a.law a.finite.L a.after.starts a.onto h' z (by omega)

end Stages

theorem Law.cop_square {u : Op S} (a : Law S) (h : Cycle n u) (e : cls (a.cop u) = 0) (i : ℕ) :
    cls (a.cop (square n i u)) = 0 := by
  rw [a.primitive_iff,rest_square,rest_square,rest_square]
  rw [(h.rest _).congr_sq ((h.rest _).add (h.rest _)) (a.primitive_iff.mp e),
    (h.rest _).cls_add_sq (h.rest _),map_add]

end Barratt.Sym

end

/-! Extension over one new vertex supplies all the sections needed
by the normalized Čech argument. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Sep

theorem simplex (a : X) {u : Op (delta a)} (h : Degree (n+1) u) (e : diff u = 0) :
    ∃ v, Degree n v ∧ diff v = u := by
  obtain ⟨v,t,hv,ht,ev⟩ := simplex_primitive a (h.grade (i := 0) rfl) e
  have E : constOp (delta a) 0 = 0 := by funext k x; simp [constOp]
  rw [ht (by omega),E,add_zero] at ev
  exact ⟨v,hv.deg rfl,ev.symm⟩

theorem short_delta (a : X) : Short (delta a) 1 := by
  intro i hi u h
  obtain ⟨n,rfl⟩ : ∃ n, i = n+1 := ⟨i-1,by omega⟩
  obtain ⟨v,_,ev⟩ := simplex a h.dim h.closed
  exact zero_cls.mpr ⟨_,ev⟩

theorem short (a : X) : Short (obj X) 1 := by
  intro i hi u h
  obtain ⟨n,rfl⟩ : ∃ n, i = n+1 := ⟨i-1,by omega⟩
  have d : Degree (n+1) ((body a).pre u) :=
    ((h.dim.grade (i := 0) rfl).pre _).deg rfl
  obtain ⟨v,hv,ev⟩ := simplex a d (by rw [← Raw.pre_diff,h.closed,Raw.pre_zero])
  apply zero_cls.mpr
  refine ⟨put a v,?_⟩
  have eb : (body a).pre (diff (put a v)) = (body a).pre u := by
    rw [Raw.pre_diff,put_pre,ev]
  apply op_ext
  intro Y y
  rcases cases' y with rfl|⟨f,rfl⟩
  · rw [(put_red a hv).diff,h.red]
  · have E := congrArg (fun w => eval w f) eb
    rw [Raw.eval_pre,Raw.eval_pre] at E
    exact E

end Sep

theorem Flexible.onto (a : Flexible S 1) (c : Table.Clean S) : Cech.Onto S := by
  intro X x
  rcases isEmpty_or_nonempty X with h|v
  · exact ⟨(P S).pt,by rw [Map.base,c.empty x]⟩
  have clean : Table.Clean (delta (none : Option X)) :=
    fun _ => funext (fun i => Fin.elim0 i)
  obtain ⟨g,eg⟩ := a (Sep.incl X) (Sep.clean X) clean (Sep.mono X) (Sep.short (Classical.choice v))
    (Sep.short_delta _) (Sep.assign c x)
  refine ⟨⟨g.app id,?_⟩,?_⟩
  · rw [← Map.natural]
    exact g.base
  · change S.res some (g.app id) = x
    rw [← Map.natural]
    have E := congrArg (fun t => t.app (Sep.full (@id X))) eg
    change g.app some = Sep.send x (Sep.full id) at E
    rw [Sep.send_full,Obj.res_id] at E
    exact E

theorem clean_iter (k : ℕ) (c : Table.Clean S) : Table.Clean (loops S k) := by
  induction k generalizing S with
  | zero => exact c
  | succ k ih => exact ih (clean_L S)

def Flexible.stages (h : Flexible S (k+1)) (a : Law S) (f : FiniteType S)
    (c : Table.Clean S) (g : Starts S (d+k)) : Stages S k d where
  law := a
  finite := f
  clean := c
  onto := (h.weaken (by omega)).onto c
  starts := g
  paths i hi := ((h.weaken (by omega : 1+i ≤ k+1)).iterated (by decide)).onto (clean_iter i c)

end Barratt.Sym

end

/-! The Eilenberg–Mac Lane object satisfies the hypotheses of the
iterated Čech calculation. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

def kPlus (n : ℕ) : Binary (K n) where
  app x := ⟨x.1.1 + x.2.1,x.1.2.1.add x.2.2.1,by
    rw [d_add,x.1.2.2,x.2.2.2,add_zero]⟩
  base := Subtype.ext (zero_add _)
  natural _ _ := rfl

theorem kPlus_cancel (x y : (K n).el X) : bin (kPlus n) x (bin (kPlus n) x y) = y := by
  apply Subtype.ext
  change x.1 + (x.1 + y.1) = y.1
  rw [← add_assoc,← sub_two x.1 x.1,sub_self,zero_add]

def kLaw (n : ℕ) : Law (K n) where
  plus := kPlus n
  sub := kPlus n
  unitL ⦃_⦄ x := Subtype.ext (zero_add x.1)
  unitR ⦃_⦄ x := Subtype.ext (add_zero x.1)
  undo ⦃_⦄ x y := kPlus_cancel x y
  redo ⦃_⦄ x y := kPlus_cancel x y

theorem kLaw_sum (n : ℕ) : rest (kLaw n).plus (fund n) =
    rest (left (K n) (K n)) (fund n) + rest (right (K n) (K n)) (fund n) := by
  apply op_ext
  intro X x
  simp only [eval_rest,eval_fund,eval_add]
  rfl

def kStages (d k : ℕ) (p : 0 < d) : Stages (K (d+k)) k d :=
  let h : Flexible (K (d+k)) (k+1) := by
    obtain ⟨j,e⟩ : ∃ j, d+k=j+1 := ⟨d+k-1,by omega⟩
    rw [e]; exact flexible_K (by omega)
  h.stages (kLaw _) (finite_K _) (clean_K _) (em_starts _)

theorem kStages_law (p : 0 < d) : (kStages d k p).law = kLaw (d+k) := rfl

end Barratt.Sym

end
