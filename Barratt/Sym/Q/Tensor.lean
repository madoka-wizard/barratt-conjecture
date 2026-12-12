import Barratt.Sym.Mixed.Detect
import Barratt.Sym.Cartan

/-! Generators for the ordinary cohomology of the evaluation cone. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Q
open Steen.Space
variable {u v w : Op S} {x y : Op (loops S k)}

variable {z : Classes (space S k)} {P : Classes (space S k) → Prop}

theorem generate_classes (a : Stages S k d) (pd : 0 < d) (pk : 0 < k)
    (pr : 0 < r) (l : r < 3*d) (b : r+1 < 2*d+k) (h : z ∈ group (space S k) (r+k+1))
    (hz : P 0) (ha : ∀ {x y}, P x → P y → P (x+y))
    (lo : ∀ y, Ordered (loops S k) d r y → P (down S k r (cls y)))
    (hi : ∀ p j, d ≤ p → 0 < j → j ≤ k → 2*p+j = r+1 →
      ∀ u, Cycle (p+k) u → P (beta k p j u)) : P z := by
  let R := fun x y => ∃ z, Cof.Rep (epsilon S k) r x y z ∧ P z
  have t : Rule S k d r R := by
    constructor
    · exact ⟨_,Cof.Rep.zero _ _,hz⟩
    · rintro _ _ _ _ ⟨_,h₁,g₁⟩ ⟨_,h₂,g₂⟩
      exact ⟨_,h₁.add h₂,ha g₁ g₂⟩
    · intro w hw rw'
      exact ⟨_,Cof.Rep.boundary _ pr hw rw',hz⟩
    · intro y hy by' e
      have cy : Cycle r y := ⟨hy,by',by obtain ⟨w,rfl⟩ := zero_cls.mp e; rw [diff_diff]⟩
      exact ⟨_,Cof.delta_rep _ pr cy,by rw [e,map_zero]; exact hz⟩
    · intro y hy
      exact ⟨_,Cof.delta_rep _ pr hy.cycle,lo y hy⟩
    · intro p j u hp hj hk e hu
      exact ⟨_,beta_rep (by omega) hj e hu,hi p j hp hj hk e u hu⟩
  obtain ⟨w,hw,rfl⟩ := h
  have g := Cof.Rep.of_cycle hw
  obtain ⟨_,v,q⟩ := stable_generate a t pd pk l b g.upper g.lower_dim g.lower_red g.glue
  rwa [v.eq g pr rfl rfl] at q

theorem generate_simple (a : Stages S k d) (pd : 0 < d) (pk : 0 < k)
    (pr : 0 < r) (l : r < 3*d) (b : r+1 < 2*d+k) (h : z ∈ group (space S k) (r+k+1))
    (hz : P 0) (ha : ∀ {x y}, P x → P y → P (x+y))
    (lo : ∀ p q, d ≤ p → d ≤ q → p+q = r → ∀ u v, Cycle p u → Cycle q v →
       P (down S k r (cls (mult 0 u v))))
    (hi : ∀ p j, d ≤ p → 0 < j → j ≤ k → 2*p+j = r+1 →
      ∀ u, Cycle (p+k) u → P (beta k p j u)) : P z := by
  apply generate_classes a pd pk pr l b h hz ha _ hi
  intro y hy
  refine hy (fun y => P (down S k r (cls y))) ?_ lo
  exact ⟨by rw [map_zero,map_zero]; exact hz,by
    intro x w gx gw
    rw [map_add,map_add]; exact ha gx gw⟩

end Q

end Barratt.Sym

end

/-! A linear section on admissible words, with prescribed values on the
words that occur as the upper coordinates of the excess squares. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Index

theorem assignment {W : Type} [AddCommGroup W] [Module F₂ W]
    (n : ℕ) (p : 0 < m) (t : List ℕ → W) :
    ∃ f : Classes (K n) →ₗ[F₂] W,
      ∀ a, Valid n a → n+a.sum=m → f (atom n a) = t a := by
  let s := (book n (m+1)).toFinset.filter (fun a => n+a.sum=m)
  have E : ∀ a ∈ s, Valid n a ∧ n+a.sum = m := by
    intro a h
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp h
    exact ⟨book_valid n _ a (List.mem_toFinset.mp h₁),h₂⟩
  let R : Classes (K n) → W → Prop := fun x y =>
    ∃ c : List ℕ → F₂, (∑ i ∈ s, c i • atom n i) = x ∧ (∑ i ∈ s, c i • t i) = y
  have H : ∃ f : Classes (K n) →ₗ[F₂] W, ∀ {x y}, R x y → f x = y := by
    apply Steen.extend_graph R
    · exact ⟨0,by simp,by simp⟩
    · rintro _ _ _ _ ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩
      exact ⟨a+b,by simp [add_smul,Finset.sum_add_distrib],by simp [add_smul,Finset.sum_add_distrib]⟩
    · rintro _ ⟨a,ha,rfl⟩
      exact Finset.sum_eq_zero fun i hi => by rw [independent s n m p E a ha i hi,zero_smul]
  obtain ⟨f,hf⟩ := H
  refine ⟨f,?_⟩
  intro a ha ea
  have mem : a ∈ s := Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr (book_mem ha (by omega)),ea⟩
  exact hf ⟨fun i => if a=i then 1 else 0,by simp [ite_smul,mem],by simp [ite_smul,mem]⟩

theorem first_le (u : List ℕ) : first u ≤ u.sum := by
  cases u with
  | nil => exact le_rfl
  | cons i u => exact Nat.le_add_right _ _

theorem cycle (n : ℕ) (u : List ℕ) : Cycle (n+u.sum) (letter n u).op := by
  rw [← weight]; exact (letter n u).cycle

end Index

namespace Q
open Index

def readBeta (d k : ℕ) : List ℕ → Classes (space (K (d+k)) k)
  | [] => 0
  | i::u => beta k (d+u.sum) (i-(d+u.sum)) (letter (d+k) u).op

theorem section_exists (d k r : ℕ) :
    ∃ f : Classes (K (d+k)) →ₗ[F₂] Classes (space (K (d+k)) k),
      ∀ p j, 0 < j → j ≤ k → 2*p+j = r+1 → p < 2*d →
        ∀ u, Valid (d+k) u → d+k+u.sum = p+k →
        f (cls (square (p+k) (p+j) (letter (d+k) u).op)) =
          beta k p j (letter (d+k) u).op := by
  obtain ⟨f,hf⟩ := assignment (d+k) (m := r+k+1) (by omega) (readBeta d k)
  refine ⟨f,?_⟩
  intro p j hj hk e l u hu eu
  have hv : Valid (d+k) ((p+j)::u) :=
    ⟨by omega,by have := first_le u; omega,by omega,hu⟩
  have E := hf _ hv (by rw [List.sum_cons]; omega)
  change f (cls (square (letter (d+k) u).wt (p+j) (letter (d+k) u).op)) =
    beta k (d+u.sum) (p+j-(d+u.sum)) (letter (d+k) u).op at E
  rwa [weight,eu,show d+u.sum=p by omega,show p+j-p=j by omega] at E

end Q

end Barratt.Sym

end

/-! For the cone over an Eilenberg–Mac Lane object, classes in the
kernel of the upper projection are represented by lower products. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Q
open Steen.Space
variable {u v w : Op S} {x y : Op (loops S k)}

variable {f : Classes S →ₗ[F₂] Classes (space S k)}
variable {z z' : Classes (space S k)}

def Split (d r : ℕ) (f : Classes S →ₗ[F₂] Classes (space S k))
    (z : Classes (space S k)) :=
  ∃ y, Ordered (loops S k) d r y ∧ z = f (proj S k z) + down S k r (cls y)

theorem Split.zero (f : Classes S →ₗ[F₂] Classes (space S k)) (d r : ℕ) : Split d r f 0 :=
  ⟨0,(Ordered.closed ..).zero,by simp⟩

theorem Split.add (h : Split d r f z) (g : Split d r f z') : Split d r f (z+z') := by
  obtain ⟨u,hu,eu⟩ := h
  obtain ⟨v,hv,ev⟩ := g
  refine ⟨u+v,(Ordered.closed ..).add hu hv,?_⟩
  rw [map_add,map_add,map_add,map_add,add_add_add_comm]
  exact congrArg₂ (· + ·) eu ev

theorem Split.down (f : Classes S →ₗ[F₂] Classes (space S k)) (pr : 0 < r)
    (h : Ordered (loops S k) d r y) : Split d r f (Q.down S k r (cls y)) := by
  have E : proj S k (Q.down S k r (cls y)) = 0 :=
    (Cof.delta_rep (epsilon S k) pr h.cycle).base_class.trans (map_zero _)
  exact ⟨_,h,by rw [E,map_zero,zero_add]⟩

theorem Split.beta_add (pd : 0 < d) (hp : d ≤ p) (hj : 0 < j) (hk : j ≤ k)
    (e : 2*p+j = r+1) (h : Cycle (p+k) u) (g : Cycle (p+k) v)
    (a : Split d r f (beta k p j u)) (b : Split d r f (beta k p j v)) :
    Split d r f (beta k p j (u+v)) := by
  by_cases q : j = 1
  · subst j
    have H := beta_one (by omega : 0 < p) hk h g
    have er : 2*p = r := by omega
    rw [er] at H
    have t := (a.add b).add (Split.down f (by omega : 0 < r)
      (Ordered.prod h.slope g.slope hp hp (by omega)))
    rw [← H,add_comm _ (beta k p 1 (u+v) + _),add_assoc (beta k p 1 (u+v)),add_self,add_zero] at t
    exact t
  rw [Q.beta_add (by omega : 0 < p) (by omega) hk h g]; exact a.add b

theorem kernel (pd : 0 < d) (pk : 0 < k) (pr : 0 < r) (l : r < 3*d) (b : r+1 < 2*d+k)
    {z : Classes (space (K (d+k)) k)} (h : z ∈ group (space (K (d+k)) k) (r+k+1))
    (e : proj _ _ z = 0) :
    ∃ y, Ordered (loops (K (d+k)) k) d r y ∧ down _ _ r (cls y) = z := by
  obtain ⟨f,hf⟩ := section_exists d k r
  have H : Split d r f z := by
    refine generate_classes (kStages d k pd) pd pk pr l b h (Split.zero ..)
      (fun a b => a.add b) (fun _ g => Split.down f pr g) ?_
    intro p j hp hj hk eq u hu
    let P := fun t => ∃ a : Op (K (d+k)), Cycle (p+k) a ∧ cls a = t ∧ Split d r f (beta k p j a)
    have G : P (cls u) := by
      refine Index.induct_atoms (P := P) ?_ ?_ ?_ (by omega) hu
      · exact ⟨0,Cycle.zero _ _,map_zero _,by
          rw [beta_zero _ _ (by omega : 0 < p) hj]; exact Split.zero ..⟩
      · rintro _ _ ⟨u,hu,rfl,eu⟩ ⟨v,hv,rfl,ev⟩
        exact ⟨_,hu.add hv,map_add _ _ _,Split.beta_add pd hp hj hk eq hu hv eu ev⟩
      · intro w hw ew
        have c := Index.cycle (d+k) w
        rw [ew] at c
        refine ⟨_,c,rfl,0,(Ordered.closed ..).zero,?_⟩
        rw [proj_beta (by omega : 0 < p) hj c,hf p j hj hk eq (by omega) w hw ew,map_zero,
          map_zero,add_zero]
    obtain ⟨v,hv,ev,gv⟩ := G
    rwa [beta_well (by omega : 0 < p) hj hk hv hu ev] at gv
  obtain ⟨y,hy,ey⟩ := H
  rw [e,map_zero,zero_add] at ey
  exact ⟨_,hy,ey.symm⟩

end Q

end Barratt.Sym

end

/-! Detecting universal classes by upper restriction and polarization.
The polarization of a lower product is tested before taking the quotient. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Q
open Steen.Space
variable {u v w : Op S} {x y : Op (loops S k)}

variable {z : Classes (space S k)}

def polar (k : ℕ) (a : Law S) : Classes (space S k) →ₗ[F₂] Classes (space (prod S S) k) :=
  act k a.plus + (act k (left S S) + act k (right S S))

theorem polar_eq (a : Law S) (z : Classes (space S k)) :
    polar k a z = act k a.plus z + (act k (left S S) z + act k (right S S) z) := rfl

theorem polar_down (a : Stages S k d) (pr : 0 < r) (h : Cycle r x) :
    polar k a.law (down S k r (cls x)) =
    down (prod S S) k r (cls (rest (together S S k) (a.bottom.law.cop x))) := by
  rw [polar_eq,act_down _ pr h.mem,act_down _ pr h.mem,act_down _ pr h.mem,
    ← map_add,← map_add,res_cls,res_cls,res_cls,← map_add,← map_add]
  congr 2
  have E : Function.Injective (rest (both S S k)) := by
    intro u v e
    have e' := congrArg (rest (together S S k)) e
    rwa [rest_rest,rest_rest,together_both,rest_id,rest_id] at e'
  apply E
  rw [rest_add,rest_add,rest_rest,rest_rest,rest_rest,rest_rest,both_plus a,both_left,
    both_right,both_together,rest_id]; rfl

theorem exterior_low (a : Stages S k d) (_pd : 0 < d) (pr : 0 < r) (l : r < 3*d) :
    Exterior (loops S k) d r (fun x => down S k r (cls x) = 0) := by
  refine ⟨⟨by rw [map_zero,map_zero],?_⟩,?_,?_,?_⟩
  · intro x y h g; rw [map_add,map_add,h,g,add_zero]
  · intro p x hp e h
    obtain ⟨u,hu,eu⟩ := a.surj h (by omega)
    rw [← Nat.two_mul] at e
    subst r
    have sq := square_eq (le_refl p) x
    rw [Nat.sub_self] at sq
    rw [← sq]
    rw [h.congr_sq hu.slope eu p,← slope_square hu.dim hu.red]
    exact Cof.delta_pull (epsilon S k) pr
      (show Cycle (2*p+k) (square (p+k) p u) by
        rw [show 2*p+k=p+k+p by omega]; exact hu.square p)
  · intro p q x y hp hq e h g
    rw [map_add,h.commute g,add_self,map_zero]
  · intro p q x y hp hq e h g hx
    rw [h.change_left a.bottom.clean (Cycle.zero _ p) g (by rw [hx,map_zero]),zero_mult,
      map_zero,map_zero]

theorem detect (pd : 0 < d) (pk : 0 < k) (pr : 0 < r)
    (l : r < 3*d) (b : r+1 < 2*d+k)
    {z : Classes (space (K (d+k)) k)} (h : z ∈ group (space (K (d+k)) k) (r+k+1))
    (e : proj _ _ z = 0) (g : polar k (kLaw _) z = 0) : z = 0 := by
  obtain ⟨y,hy,rfl⟩ := kernel pd pk pr l b h e
  let a := kStages d k pd
  change polar k a.law _ = 0 at g
  rw [polar_down a pr hy.cycle] at g
  have G := detect_cop a pr (by omega) hy.cycle g
  exact hy.primitive a.bottom.clean a.bottom.finite a.bottom.starts a.bottom.law l G
    (exterior_low a pd pr l)

end Q

end Barratt.Sym

end

/-! Quadratic polarization commutes with squares. The excess-one generator
has a diagonal tensor as its polarization. Higher excess gives zero. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Q
open Steen.Space
variable {u v w : Op S} {x y : Op (loops S k)}

variable {z z' : Classes (space S k)} {a : Law S}

theorem op_mem {z : Classes S} (h : z ∈ group S n) (i : ℕ) : op S n i z ∈ group S (n+i) := by
  obtain ⟨u,h,rfl⟩ := h
  rw [op_cycle h]; exact (h.square i).mem

theorem op_nat (f : Map S T) {z : Classes T} (h : z ∈ group T n) (i : ℕ) :
    res f (op T n i z) = op S n i (res f z) := by
  obtain ⟨u,h,rfl⟩ := h
  rw [op_cycle h,res_cls,res_cls,op_cycle (h.rest _),rest_square]

theorem proj_sq (h : z ∈ group (space S k) n) (i : ℕ) :
    proj S k (op (space S k) n i z) = op S n i (proj S k z) :=
  op_nat _ h i

theorem polar_sq (a : Law S) (h : z ∈ group (space S k) n) (i : ℕ) :
    polar k a (op (space S k) n i z) = op (space (prod S S) k) n i (polar k a z) := by
  rw [polar_eq,polar_eq,act_sq _ h,act_sq _ h,act_sq _ h,map_add,map_add]

theorem polar_beta (hp : 0 < p) (hj : 1 < j) (hk : j ≤ k) (h : Cycle (p+k) u)
    (e : cls (a.cop u) = 0) : polar k a (beta k p j u) = 0 := by
  have E := a.primitive_iff.mp e
  have l := h.rest (left S S)
  have r := h.rest (right S S)
  have h' : 0 < j := by omega
  rw [polar_eq,act_beta _ hp h' h,act_beta _ hp h' h,act_beta _ hp h' h,
    beta_well hp h' hk (h.rest _) (l.add r) E,beta_add hp hj hk l r,add_self]

theorem polar_one (hp : 0 < p) (hk : 0 < k) (h : Cycle (p+k) u)
    (e : cls (a.cop u) = 0) : polar k a (beta k p 1 u) =
    down (prod S S) k (2*p)
      (cls (rest (together S S k) (cross (slope k u) (slope k u)))) := by
  have E := a.primitive_iff.mp e
  have l := h.rest (left S S)
  have r := h.rest (right S S)
  rw [polar_eq,act_beta _ hp (by decide : 0 < 1) h,act_beta _ hp (by decide : 0 < 1) h,
    act_beta _ hp (by decide : 0 < 1) h,beta_well hp (by decide : 0 < 1) hk (h.rest _) (l.add r) E,
    beta_one hp hk l r,slope_rest,slope_rest,cross,rest_mult]
  rfl

theorem compare (pd : 0 < d) (pk : 0 < k) (pr : 0 < r)
    (l : r < 3*d) (b : r+1 < 2*d+k)
    {z z' : Classes (space (K (d+k)) k)} (h : z ∈ group (space (K (d+k)) k) (r+k+1))
    (h' : z' ∈ group (space (K (d+k)) k) (r+k+1))
    (e : proj _ _ z = proj _ _ z') (g : polar k (kLaw _) z = polar k (kLaw _) z') :
    z = z' :=
  rev_add.mp (detect pd pk pr l b ((group _ _).add_mem h h') (by rw [map_add,e,add_self])
    (by rw [map_add,g,add_self]))

end Q

end Barratt.Sym

end

/-! Polarization with values in ordered tensors. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Q
open Steen.Space
variable {u v w : Op S} {x y : Op (loops S k)}

def tensor (S : Obj) (k r : ℕ) (u v : Op (loops S k)) :=
  down (prod S S) k r (cls (rest (together S S k) (cross u v)))

theorem polar_product (a : Stages S k d) (pr : 0 < r)
    (h : Cycle p x) (g : Cycle q y) (e : p+q=r) (l : p < 2*d) (l' : q < 2*d) :
    polar k a.law (down S k r (cls (mult 0 x y))) =
      tensor S k r x y + tensor S k r y x := by
  subst r
  let b := a.bottom
  rw [polar_down a pr (h.prod g),← res_cls,b.law.cop_prod b.clean h g (b.law.cop_low b.clean b.finite b.starts h l)
      (b.law.cop_low b.clean b.finite b.starts g l'),
    map_add,map_add]
  rfl

theorem sq_tensor (pr : 0 < r) (h : Cycle p x) (g : Cycle q y) (e : p+q=r) (i : ℕ) :
    op (space (prod S S) k) (r+k+1) i (tensor S k r x y) =
      ∑ j ∈ Finset.range (i+1), tensor S k (r+i) (square p j x) (square q (i-j) y) := by
  subst r
  let f := together S S k
  unfold tensor down space
  rw [Cof.delta_sq _ pr ((h.cross g).rest f),← rest_square,← res_cls,
    cartan_cross h g,map_sum,map_sum]
  rfl

theorem tensor_mem (pr : 0 < r) (h : Cycle p x) (g : Cycle q y) (e : p+q=r) :
    tensor S k r x y ∈ group (space (prod S S) k) (r+k+1) := by
  subst r
  exact (Cof.delta_rep (epsilon _ _) pr ((h.cross g).rest (together S S k))).mem

theorem down_mem (pr : 0 < r) (h : Cycle r x) :
    down S k r (cls x) ∈ group (space S k) (r+k+1) :=
  (Cof.delta_rep (epsilon _ _) pr h).mem

theorem proj_down (pr : 0 < r) (h : Cycle r x) :
    proj S k (down S k r (cls x)) = 0 :=
  (Cof.delta_rep (epsilon _ _) pr h).base_class.trans (map_zero _)

end Q

end Barratt.Sym

end
