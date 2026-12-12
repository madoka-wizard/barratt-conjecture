import Barratt.Sym.EMStages
import Barratt.Steenrod.Family

/-! Pair representatives of classes on the cone of a map from a suspension. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Cof
variable {f : Map (susp S k) T} {g : Map (susp U k) V}
variable {x x' : Op T} {y y' : Op S} {z z' : Classes (obj f)}

def Rep (f : Map (susp S k) T) (r : ℕ) (x : Op T) (y : Op S)
    (z : Classes (obj f)) := ∃ w, Cycle (r+k+1) w ∧ fst w = x ∧ low w = y ∧ cls w = z

theorem Rep.of_cycle {w : Op (obj f)} (h : Cycle (r+k+1) w) :
    Rep f r (fst w) (low w) (cls w) := ⟨_,h,rfl,rfl,rfl⟩

theorem rep_exists (f : Map (susp S k) T) (h : Cycle (r+k+1) x)
    (d : Degree r y) (b : Reduced y) (e : pull f x = diff y) : ∃ z, Rep f r x y z := by
  obtain ⟨w,hw,ew,gw⟩ := low_realize f h d b e
  exact ⟨_,_,hw,ew,gw,rfl⟩

theorem Rep.zero (f : Map (susp S k) T) (r : ℕ) : Rep f r 0 0 0 :=
  ⟨0,Cycle.zero _ _,rfl,low_zero,map_zero _⟩

theorem Rep.upper (h : Rep f r x y z) : Cycle (r+k+1) x := by
  obtain ⟨_,h,rfl,_,_⟩ := h
  exact fst_cycle h

theorem Rep.lower_dim (h : Rep f r x y z) : Degree r y := by
  obtain ⟨_,h,_,rfl,_⟩ := h
  exact low_dim h.dim

theorem Rep.lower_red (h : Rep f r x y z) : Reduced y := by
  obtain ⟨_,h,_,rfl,_⟩ := h
  exact low_red h.red

theorem Rep.glue (h : Rep f r x y z) : pull f x = diff y := by
  obtain ⟨_,h,rfl,rfl,_⟩ := h
  exact (low_diff h).symm

theorem Rep.mem (h : Rep f r x y z) : z ∈ group (obj f) (r+k+1) := by
  obtain ⟨_,h,_,_,rfl⟩ := h; exact h.mem

theorem Rep.base_class (h : Rep f r x y z) : res (base f) z = cls x := by
  obtain ⟨_,_,rfl,_,rfl⟩ := h; rfl

theorem Rep.add (h : Rep f r x y z) (g : Rep f r x' y' z') :
    Rep f r (x+x') (y+y') (z+z') := by
  obtain ⟨u,h,rfl,rfl,rfl⟩ := h
  obtain ⟨v,g,rfl,rfl,rfl⟩ := g
  exact ⟨_,h.add g,rfl,low_add _ _,map_add _ _ _⟩

theorem Rep.nat {a : Map S U} {c : Map T V} (e : f.then c = (suspMap a k).then g)
    {x : Op V} {y : Op U} {z : Classes (obj g)} (h : Rep g r x y z) :
    Rep f r (rest c x) (rest a y) (res (induced e) z) := by
  obtain ⟨v,h,rfl,rfl,rfl⟩ := h
  exact ⟨_,h.rest _,fst_induced _ _,low_nat e v,rfl⟩

theorem Rep.exact_iff (h : Rep f r x y z) (p : 0 < r) :
    z = 0 ↔ ∃ b, Degree (r+k) b ∧ Reduced b ∧ diff b = x ∧ cls y = cls (pull f b) := by
  obtain ⟨_,h,rfl,rfl,rfl⟩ := h; exact low_exact h p

theorem Rep.eq (h : Rep f r x y z) (g : Rep f r x' y' z') (p : 0 < r)
    (e : x = x') (l : cls y = cls y') : z = z' := by
  apply rev_add.mp
  apply ((h.add g).exact_iff p).mpr
  exact ⟨0,Degree.zero _ _,Reduced.zero _,by rw [e,cancel,diff_zero],
    by rw [pull,rest_zero,des_zero,map_add,l,add_self,map_zero]⟩

theorem Rep.off (h : Rep f r 0 y z) : Cycle r y :=
  ⟨h.lower_dim,h.lower_red,by rw [← h.glue,pull,rest_zero,des_zero]⟩

theorem rep_off (f : Map (susp S k) T) (h : Cycle r y) : ∃ z, Rep f r 0 y z :=
  rep_exists f (Cycle.zero _ _) h.dim h.red (by rw [pull,rest_zero,des_zero,h.closed])

theorem Rep.boundary (f : Map (susp S k) T) (p : 0 < r) (d : Degree (r+k) x) (b : Reduced x) :
    Rep f r (diff x) (pull f x) 0 := by
  obtain ⟨z,h⟩ := rep_exists f (show Cycle (r+k+1) (diff x) from ⟨d.diff,b.diff,diff_diff _⟩)
    (des_dim (d.rest f)) (des_red (b.rest f))
    (by rw [pull,rest_diff,des_diff (b.rest f)])
  rwa [← (h.exact_iff p).mpr ⟨_,d,b,rfl,rfl⟩]

end Cof

end Barratt.Sym

end

/-! Primitives with fixed upper coordinate and prescribed zero lower coordinate. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Cof
variable {f : Map (susp S k) T} {g : Map (susp U k) V}
variable {x x' : Op T} {y y' : Op S} {z z' : Classes (obj f)}

variable {u v : Op (obj f)}

theorem low_diff_all (h : Reduced u) :
    diff (low u) + low (diff u) = pull f (fst u) := by
  rw [low,low,← des_diff (snd_red h),← des_add,snd_diff]; rfl

open Tent in
theorem prescribed_fst (h : Cycle (n+1+1) u) (d : Degree (n+1) x)
    (b : Reduced x) (e : diff x = fst u) (g : cls (snd u) = cls (rest f x)) :
    ∃ w, Degree (n+1) w ∧ Reduced w ∧ diff w = u ∧ fst w = x := by
  obtain ⟨a,da,ra,ha⟩ := primitive ((snd_dim h.dim).add (d.rest f))
    ((snd_red h.red).add (b.rest f)) (by rw [map_add,g,add_self])
  let t := h.rest (side f)
  let c := Tent.contract t.dim t.red + diff (extend da ra)
  have hc : rest f x = rest (inc _) c := by
    unfold c
    rw [rest_add,inc_contract,rest_diff,inc_extend,ha]
    change _ = snd u + (snd u + _)
    rw [← add_assoc,cancel,zero_add]
  refine ⟨bind x c hc,dim d ((contract_dim t.dim t.red).add (extend_dim da ra).diff),red b,
    op_eq ?_ ?_,rfl⟩
  · rw [rest_diff,bind_base,e]; rfl
  · rw [rest_diff,bind_side]
    unfold c
    rw [diff_add,contract_diff t,diff_diff,add_zero]

theorem prescribed (h : Cycle (n+k+1+1) u)
    (d : Degree (n+k+1) x) (b : Reduced x) (e : diff x = fst u)
    (l : low u = 0) (p : pull f x = 0) :
    ∃ w, Degree (n+k+1) w ∧ Reduced w ∧ diff w = u ∧ fst w = x ∧ low w = 0 := by
  have E : Cycle (n+1+k) (snd u + rest f x) := by
    rw [show n+1+k=n+k+1 by omega]
    exact ⟨(snd_dim h.dim).add (d.rest _),(snd_red h.red).add (b.rest _),
      by rw [diff_add,differential h,← rest_diff,e,cancel]⟩
  have G := (des_exact E (by omega)).mpr (by
    rw [des_add]; change cls (low u + pull f x) = 0
    rw [l,p,zero_add,map_zero])
  rw [map_add,rev_add] at G
  obtain ⟨w,dw,rw',ew,fw⟩ := prescribed_fst h d b e G
  have z := low_diff_all rw'
  rw [ew,fw,l,add_zero,p] at z
  obtain ⟨t,ht,ft,lt⟩ := low_realize f (Cycle.zero _ (n+k+1)) (low_dim dw)
    (low_red rw') (by rw [pull,rest_zero,des_zero,z])
  exact ⟨_,dw.add ht.dim,rw'.add ht.red,by rw [diff_add,ew,ht.closed,add_zero],
    by rw [fst_add,fw,ft,add_zero],by rw [low_add,lt,cancel]⟩

end Cof

end Barratt.Sym

end

/-! The connecting map and its compatibility with squares, expressed on
the ambient vector spaces and specified on the appropriate homogeneous parts. -/
noncomputable section
namespace Barratt.Sym
open AS


variable {S T U V : Obj} {X Y Z : Type} {n m i j k d r p q : ℕ}

namespace Cof
variable {f : Map (susp S k) T} {g : Map (susp U k) V}
variable {x x' : Op T} {y y' : Op S} {z z' : Classes (obj f)}

open Steen.Space

theorem delta_exists (f : Map (susp S k) T) (r : ℕ) :
    ∃ D : Classes S →ₗ[F₂] Classes (obj f), 0 < r →
      ∀ {y z}, Rep f r 0 y z → D (cls y) = z := by
  by_cases p : 0 < r
  · obtain ⟨D,hD⟩ := Steen.extend_graph
      (fun a z => ∃ y, Rep f r 0 y z ∧ cls y = a) ⟨_,Rep.zero _ _,map_zero _⟩ (by
        rintro _ _ _ _ ⟨u,h,rfl⟩ ⟨v,g,rfl⟩
        exact ⟨u+v,by simpa only [zero_add] using h.add g,map_add _ _ _⟩) (by
        rintro _ ⟨u,h,g⟩
        exact h.eq (Rep.zero _ _) p rfl (by rw [g,map_zero]))
    exact ⟨D,fun _ {_ _} g => hD ⟨_,g,rfl⟩⟩
  exact ⟨0,fun h => (p h).elim⟩

def delta (f : Map (susp S k) T) (r : ℕ) := (delta_exists f r).choose

theorem Rep.delta (h : Rep f r 0 y z) (p : 0 < r) : Cof.delta f r (cls y) = z :=
  (delta_exists f r).choose_spec p h

theorem delta_rep (f : Map (susp S k) T) (p : 0 < r) (h : Cycle r y) :
    Rep f r 0 y (delta f r (cls y)) := by
  obtain ⟨v,hv⟩ := rep_off f h
  rwa [hv.delta p]

theorem delta_nat {a : Map S U} {c : Map T V} (e : f.then c = (suspMap a k).then g)
    {z : Classes U} (p : 0 < r) (h : z ∈ group U r) :
    res (induced e) (delta g r z) = delta f r (res a z) := by
  obtain ⟨u,h,rfl⟩ := h
  exact ((delta_rep g p h).nat e).delta p |>.symm

theorem delta_exact (f : Map (susp S k) T) (p : 0 < r) (h : Cycle r y) :
    delta f r (cls y) = 0 ↔ ∃ x, Cycle (r+k) x ∧ cls y = cls (pull f x) := by
  rw [(delta_rep f p h).exact_iff p]
  exact ⟨fun ⟨x,d,b,e,z⟩ => ⟨x,⟨d,b,e⟩,z⟩,fun ⟨x,d,z⟩ => ⟨x,d.dim,d.red,d.closed,z⟩⟩

theorem delta_pull (f : Map (susp S k) T) (p : 0 < r) (h : Cycle (r+k) x) :
    delta f r (cls (pull f x)) = 0 := (delta_exact f p (pull_cycle h f)).mpr ⟨_,h,rfl⟩

theorem delta_sq (f : Map (susp S k) T) (p : 0 < r) (h : Cycle r y) (i : ℕ) :
    op (obj f) (r+k+1) i (delta f r (cls y)) = delta f (r+i) (cls (square r i y)) := by
  obtain ⟨u,hu,eu,gu,zu⟩ := delta_rep f p h
  rw [← zu,op_cycle hu]
  symm
  have E : Cycle (r+i+k+1) (square (r+k+1) i u) := by
    rw [show r+i+k+1=r+k+1+i by omega]; exact hu.square i
  exact Rep.delta (r := r+i) (f := f)
    ⟨_,E,by rw [fst_square,eu,Adem.square_zero],by rw [low_square hu.dim eu hu.red,gu],rfl⟩
    (by omega)

theorem exact_at (p : 0 < r) (h : z ∈ group (obj f) (r+k+1))
    (e : res (base f) z = 0) : ∃ y, Cycle r y ∧ delta f r (cls y) = z := by
  obtain ⟨u,hu,rfl⟩ := h
  have H := Rep.of_cycle hu
  obtain ⟨v,hv,rv,ev⟩ := primitive H.upper.dim H.upper.red (H.base_class.symm.trans e)
  have G := H.add (Rep.boundary f p hv rv)
  rw [ev,cancel,add_zero] at G
  exact ⟨_,G.off,G.delta p⟩

end Cof

end Barratt.Sym

end
