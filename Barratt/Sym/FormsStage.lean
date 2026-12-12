import Barratt.Sym.Theta.Boundary
import Barratt.Sym.Q.BridgeExact

/-! Quadratic cohomology does not change on adjoining an arbitrary
cochain parameter. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}


def formsPlus (n : ℕ) : Binary (forms n) where
  app x := ⟨x.1.1 + x.2.1,x.1.2.add x.2.2⟩
  base := Subtype.ext (zero_add _)
  natural _ _ := rfl

theorem forms_cancel (x y : (forms n).el X) :
    bin (formsPlus n) x (bin (formsPlus n) x y) = y := by
  apply Subtype.ext
  change x.1 + (x.1 + y.1) = y.1
  rw [← add_assoc,← sub_two x.1 x.1,sub_self,zero_add]

def formsLaw (n : ℕ) : Law (forms n) where
  plus := formsPlus n
  sub := formsPlus n
  unitL ⦃_⦄ x := Subtype.ext (zero_add x.1)
  unitR ⦃_⦄ x := Subtype.ext (add_zero x.1)
  undo ⦃_⦄ x y := forms_cancel x y
  redo ⦃_⦄ x y := forms_cancel x y

theorem describe_eq (f g : Map S (forms n)) (e : rest f (free n) = rest g (free n)) :
    f=g := by
  apply Map.ext
  intro X x
  apply Subtype.ext
  have E := congrArg (fun u => eval u x) e
  simpa only [eval_rest,eval_free] using E

theorem flexible_forms (n d : ℕ) : Flexible (forms n) d := by
  intro A B i _ _ hi _ _ f
  obtain ⟨v,hv,rv,ev⟩ := hi.extend ((free_dim n).rest f) ((free_red n).rest f)
  exact ⟨describe hv rv,describe_eq _ _ (by rw [← rest_rest,describe_free,ev])⟩

def formsStages (n d k : ℕ) : Stages (forms n) k d :=
  (flexible_forms _ _).stages (formsLaw _) (finite_forms _) (clean_forms _) (Theta.forms_starts _ _)

namespace Q

theorem forms_zero (n k : ℕ) (pr : 0 < r)
    {z : Classes (space (forms n) k)} (h : z ∈ group (space (forms n) k) (r+k+1)) :
    z = 0 := by
  have E : proj (forms n) k z = 0 := by
    obtain ⟨x,hx,rfl⟩ := h
    exact Theta.forms_starts n (r+k+2) (by omega) (Cof.fst_cycle hx)
  obtain ⟨y,hy,ey⟩ := Cof.exact_at (f := epsilon (forms n) k) pr h E
  rw [← ey,(formsStages n (r+1) k).bottom.starts (by omega) hy,map_zero]

theorem forms_axis (a : Stages S k d) (n : ℕ) (pr : 0 < r)
    {z : Classes (space (prod S (forms n)) k)}
    (h : z ∈ group (space (prod S (forms n)) k) (r+k+1))
    (l : act k (axis S (forms n)) z = 0) : z = 0 := by
  let b := formsStages n (r+2) k
  have m := forms_zero n k pr (act_mem (other S _) h)
  obtain ⟨y,hy,ey⟩ := bridge_lift a b pr (by omega) h
  have H := mixed_low a.bottom.clean b.bottom.clean b.bottom.finite a.bottom.starts
    b.bottom.starts hy.toCycle (by omega) hy.l hy.r'
  rw [cut_fixed l m,H,map_zero] at ey
  exact ey.symm

end Q

end Barratt.Sym
