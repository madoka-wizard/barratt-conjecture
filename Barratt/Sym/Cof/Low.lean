import Barratt.Sym.Descent

/-! Mapping cones of maps out of an iterated suspension. The
coordinates live directly on the two unsuspended objects. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i k d : ℕ}

namespace Cof
variable {f : Map (susp S k) T} {g : Map (susp U k) V}
variable {u v : Op (obj f)} {x : Op T} {y : Op S}

def low (u : Op (obj f)) := des S k (snd u)
def pull (f : Map (susp S k) T) (x : Op T) := des S k (rest f x)

theorem low_dim (h : Degree (n+k+1) u) : Degree n (low u) := des_dim (snd_dim h)
theorem low_red (h : Reduced u) : Reduced (low u) := des_red (snd_red h)
theorem low_zero : low (0 : Op (obj f)) = 0 := by rw [low,snd_zero,des_zero]
theorem low_add (u v : Op (obj f)) : low (u+v) = low u + low v := by
  rw [low,snd_add,des_add]; rfl

theorem low_diff (h : Cycle (n+k+1) u) : diff (low u) = pull f (fst u) := by
  rw [low,← des_diff (snd_red h.red),differential h]; rfl

theorem low_nat {a : Map S U} {c : Map T V} (h : f.then c = (suspMap a k).then g)
    (u : Op (obj g)) : low (rest (induced h) u) = rest a (low u) := by
  rw [low,snd_induced,des_map]; rfl

theorem low_square (d : Degree (n+k+1) u) (h : fst u = 0) (r : Reduced u) (i : ℕ) :
    low (square (n+k+1) i u) = square n i (low u) := by
  rw [low,snd_square d h,des_square (snd_dim d) (snd_red r)]; rfl

theorem low_cycle (h : Cycle (n+k+1) u) (e : fst u = 0) : Cycle n (low u) :=
  ⟨low_dim h.dim,low_red h.red,by rw [low_diff h,e,pull,rest_zero,des_zero]⟩

theorem pull_cycle (h : Cycle (n+k) x) (f : Map (susp S k) T) :
    Cycle n (pull f x) := des_cycle (h.rest _)

theorem low_realize (f : Map (susp S k) T)
    (h : Cycle (n+k+1) x) (d : Degree n y) (r : Reduced y) (e : pull f x = diff y) :
    ∃ u : Op (obj f), Cycle (n+k+1) u ∧ fst u = x ∧ low u = y := by
  have z : cls (rest f x) = 0 := by
    have q : Cycle (n+1+k) (rest f x) := by rw [show n+1+k=n+k+1 by omega]; exact h.rest f
    apply (des_exact q (by omega)).mpr
    change cls (pull f x) = 0
    rw [e,cls_diff]
  obtain ⟨a,da,ra,ea⟩ := primitive (h.dim.rest f) (h.red.rest f) z
  have b : Cycle n (y+des S k a) :=
    ⟨d.add (des_dim da),r.add (des_red ra),by
      rw [diff_add,← des_diff ra,ea,← e]; exact cancel _⟩
  obtain ⟨c,hc,ec⟩ := des_surj b k
  have g : rest f x = diff (c+a) := by rw [diff_add,hc.closed,zero_add,ea]
  refine ⟨_,pair_cycle h (hc.dim.add da) (hc.red.add ra) g,rfl,?_⟩
  rw [low,snd_pair,des_add,ec,add_assoc,cancel,add_zero]

theorem low_exact (h : Cycle (n+k+1) u) (p : 0 < n) :
    cls u = 0 ↔ ∃ a : Op T, Degree (n+k) a ∧ Reduced a ∧ diff a = fst u ∧
      cls (low u) = cls (pull f a) := by
  have eq : cls u = 0 ↔ ∃ a : Op T, Degree (n+k) a ∧ Reduced a ∧ diff a = fst u ∧
      cls (snd u) = cls (rest f a) := by
    cases t : n+k with
    | zero => omega
    | succ m => exact exact_iff (by rw [← t]; exact h)
  rw [eq]
  apply exists_congr
  intro a
  refine and_congr_right (fun d => and_congr_right (fun r => and_congr_right (fun ea => ?_)))
  have g : Cycle (n+k) (snd u + rest f a) :=
    ⟨(snd_dim h.dim).add (d.rest f),(snd_red h.red).add (r.rest f),by
      rw [diff_add,differential h,← rest_diff,ea,cancel]⟩
  have z := des_exact g p
  rwa [des_add,map_add,map_add,rev_add,rev_add] at z

end Cof


end Barratt.Sym
