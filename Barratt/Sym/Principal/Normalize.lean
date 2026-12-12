import Barratt.Sym.Law

/-! The Čech nerve of a projection with clean total space.
We use this version for principal cochain bundles with arbitrary base. -/
noncomputable section
namespace Barratt.Sym
open AS


structure Principal where
  base : Obj
  total : Obj
  fiber : Obj
  proj : Map total base
  cleanTotal : Table.Clean total
  cleanFiber : Table.Clean fiber

namespace Principal
variable {S : Principal} {T U V : Obj} {X Y Z : Type} {n m i j k d r : ℕ}

abbrev Row (S : Principal) (n : ℕ) (X : Type) :=
  {z : Fin (n+1) → S.total.el X // ∀ i j, S.proj.app (z i) = S.proj.app (z j)}

def nerve (S : Principal) (n : ℕ) : Obj where
  el := Row S n
  res f x := ⟨fun i => S.total.res f (x.1 i),fun i j => by
    rw [Map.natural,Map.natural,x.2 i j]⟩
  pt := ⟨fun _ => S.total.pt,fun _ _ => rfl⟩
  res_pt _ := Subtype.ext (funext fun _ => S.total.res_pt _)
  res_id _ := Subtype.ext (funext fun _ => S.total.res_id _)
  res_res _ _ _ := Subtype.ext (funext fun _ => S.total.res_res _ _ _)

theorem clean (S : Principal) (n : ℕ) : Table.Clean (nerve S n) :=
  fun x => Subtype.ext (funext fun i => S.cleanTotal (x.1 i))

def part (S : Principal) (n : ℕ) (i : Fin (n+1)) : Map (nerve S n) S.total :=
  ⟨fun x => x.1 i,rfl,fun _ _ => rfl⟩

def reorder (S : Principal) (a : Fin (m+1) → Fin (n+1)) : Map (nerve S n) (nerve S m) where
  app x := ⟨x.1 ∘ a,fun i j => x.2 (a i) (a j)⟩
  base := rfl
  natural _ _ := rfl

def skip (n i : ℕ) (j : Fin (n+1)) : Fin (n+2) :=
  ⟨if j.val < i then j.val else j.val+1,by split <;> omega⟩

def face (S : Principal) (n i : ℕ) := reorder S (skip n i)

theorem faces (S : Principal) (n : ℕ) (h : i ≤ j) :
    (face S (n+1) (j+1)).then (face S n i) = (face S (n+1) i).then (face S n j) := by
  apply Map.ext
  intro X x
  apply Subtype.ext
  funext k
  change x.1 (skip _ (j+1) (skip _ i k)) = x.1 (skip _ i (skip _ j k))
  apply congrArg x.1
  apply Fin.ext
  simp only [skip]
  split_ifs <;> omega

def repeatAt (n i : ℕ) (j : Fin (n+1)) : Fin (n+1) :=
  ⟨if j.val = i+1 then i else j.val,by split <;> omega⟩
def erase (S : Principal) (n i : ℕ) := reorder S (repeatAt n i)

/-- Vanishing on a specified pair of equal adjacent entries. -/
def Drops (u : Op (nerve S n)) (i : ℕ) :=
  ∀ ⦃X : Type⦄ (x : (nerve S n).el X), ∀ (h : i < n),
    x.1 ⟨i,by omega⟩ = x.1 ⟨i+1,by omega⟩ → eval u x = 0

def Normal (u : Op (nerve S n)) := ∀ i < n, Drops u i

theorem Drops.erase {u : Op (nerve S n)} (h : Drops u i) (e : i < n) :
    rest (Principal.erase S n i) u = 0 := by
  apply op_ext
  intro X x
  rw [eval_rest,eval_zero]
  apply h _ e
  change x.1 (repeatAt _ _ _) = x.1 (repeatAt _ _ _)
  apply congrArg x.1
  apply Fin.ext
  simp only [repeatAt]
  split_ifs <;> omega

theorem same (x : (nerve S n).el X) (h : i < n)
    (e : x.1 ⟨i,by omega⟩ = x.1 ⟨i+1,by omega⟩) : (erase S n i).app x = x := by
  apply Subtype.ext
  funext j
  change x.1 (repeatAt n i j) = x.1 j
  by_cases q : j.val = i+1
  · rw [show j=⟨i+1,by omega⟩ from Fin.ext q]
    exact (congrArg x.1 (show repeatAt n i ⟨i+1,_⟩ = ⟨i,_⟩ from Fin.ext (if_pos rfl))).trans e
  rw [show repeatAt n i j = j from Fin.ext (if_neg q)]

end Principal

end Barratt.Sym

end

/-! Horizontal differential on the normalized Čech complex. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Principal
variable {S : Principal} {T U V : Obj} {X Y Z : Type} {n m i j k d r : ℕ}

variable {u v : Op (nerve S n)}

def alt (u : Op (nerve S n)) : Op (nerve S (n+1)) :=
  ∑ i ∈ Finset.range (n+2), rest (face S n i) u

@[simp] theorem alt_zero : alt (0 : Op (nerve S n)) = 0 := by simp [alt]

theorem alt_add (u v : Op (nerve S n)) : alt (u+v) = alt u + alt v := by
  simp only [alt,rest_add,Finset.sum_add_distrib]

theorem alt_diff (u : Op (nerve S n)) : alt (diff u) = diff (alt u) := by
  simp only [alt,diff_sum,rest_diff]

theorem dim_alt (h : Degree d u) : Degree d (alt u) := by
  suffices Grade (d+1) 0 (alt u) from this.deg rfl
  intro k hk x
  simp only [alt,Finset.sum_apply]
  exact Finset.sum_eq_zero fun j _ => ((h.rest (face S n j)).grade rfl) _ hk x

theorem alt_alt (u : Op (nerve S n)) : alt (alt u) = 0 := by
  simp only [alt,rest_sum,rest_rest]
  rw [← Finset.sum_product']
  let flip := fun a : ℕ × ℕ => if a.2 < a.1 then (a.2,a.1-1) else (a.2+1,a.1)
  apply Finset.sum_involution (fun a _ => flip a)
  · rintro ⟨i,j⟩ _
    rw [rev_sum]
    simp only [flip]
    split
    · have eq := faces S n (i := j) (j := i-1) (by omega)
      rw [show i - 1 + 1 = i by omega] at eq
      rw [eq]
    · rw [faces S n (i := i) (j := j) (by omega)]
  · rintro ⟨i,j⟩ _ _
    simp only [flip]
    split <;> simp only [ne_eq,Prod.mk.injEq] <;> omega
  · rintro ⟨i,j⟩ h
    simp only [flip,Finset.mem_product,Finset.mem_range] at *
    split <;> omega
  · rintro ⟨i,j⟩ _
    by_cases h : j < i
    · simp [flip,h,show ¬i-1 < j by omega,show i-1+1 = i by omega]
    · simp [flip,h,show i < j+1 by omega]

theorem Normal.add (h : Normal u) (g : Normal v) : Normal (u+v) := by
  intro i hi X x hx he
  rw [eval_add,h i hi x hx he,g i hi x hx he,add_zero]

theorem Normal.diff (h : Normal u) : Normal (Sym.diff u) := by
  intro i hi X x hx he
  rw [eval_diff,h i hi x hx he,AS.d_zero]

theorem Normal.red (hn : 0 < n) (h : Normal u) : Reduced u := fun ⦃_⦄ =>
  h 0 hn _ hn rfl

theorem Normal.alt (h : Normal u) : Normal (Principal.alt u) := by
  intro i hi X x _ he
  have E : (face S n i).app x = (face S n (i+1)).app x := by
    apply Subtype.ext
    funext j
    change x.1 (skip n i j) = x.1 (skip n (i+1) j)
    by_cases q : j.val = i
    · rw [show skip n i j = ⟨i+1,by omega⟩ by apply Fin.ext; simp [skip,q],
          show skip n (i+1) j = ⟨i,by omega⟩ by apply Fin.ext; simp [skip,q],he]
    apply congrArg x.1
    apply Fin.ext
    simp only [skip]; split_ifs <;> omega
  let a := fun j => eval u ((face S n j).app x)
  suffices (∑ j ∈ Finset.range (n+2), a j) = 0 by
    funext l
    exact (by simpa only [Principal.alt,a,eval,rest,Finset.sum_apply,Map.natural] using congrFun this l)
  have e : a i = a (i+1) := by unfold a; rw [E]
  have sub : ({i,i+1} : Finset ℕ) ⊆ Finset.range (n+2) := by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rw [Finset.mem_range]; omega
  rw [← Finset.sum_sdiff sub,Finset.sum_insert (by simp),Finset.sum_singleton,e,
    ← sub_two (a (i+1)) (a (i+1)),sub_self,add_zero]
  apply Finset.sum_eq_zero
  intro j hj
  simp only [Finset.mem_sdiff,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton] at hj
  by_cases q : j < i
  · apply h (i-1) (by omega) _ (by omega)
    change x.1 (skip _ _ _) = x.1 (skip _ _ _)
    convert he using 2 <;> apply Fin.ext <;> simp only [skip] <;> split_ifs <;> omega
  · apply h i (by omega) _ (by omega)
    change x.1 (skip _ _ _) = x.1 (skip _ _ _)
    convert he using 2 <;> apply Fin.ext <;> simp only [skip] <;> split_ifs <;> omega

end Principal

end Barratt.Sym

end

/-! Exactness of the horizontal rows, using a distinct section on each vertex set. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Principal
variable {S : Principal} {T U V : Obj} {X Y Z : Type} {n m i j k d r : ℕ}

def Onto (S : Principal) := ∀ ⦃X : Type⦄, Function.Surjective (@S.proj.app X)

variable (s : Onto S)

def diag (S : Principal) (n : ℕ) : Map S.total (nerve S n) :=
  ⟨fun x => ⟨fun _ => x,fun _ _ => rfl⟩,rfl,fun _ _ => rfl⟩

def dest (S : Principal) (n : ℕ) : Map (nerve S n) S.base := (part S n 0).then S.proj

theorem dest_any (x : (nerve S n).el X) (i : Fin (n+1)) :
    (dest S n).app x = S.proj.app (x.1 i) := x.2 _ _

theorem dest_face (x : (nerve S (n+1)).el X) (i : ℕ) :
    (dest S n).app ((face S n i).app x) = (dest S (n+1)).app x :=
  x.2 (skip n i 0) 0

def sectionOf (s : Onto S) (x : S.base.el X) : S.total.el X := Classical.choose (s x)

theorem section_end (x : S.base.el X) : S.proj.app (sectionOf s x) = x :=
  Classical.choose_spec (s x)

def prefixPath (s : Onto S) (x : (nerve S n).el X) : (nerve S (n+1)).el X :=
  let a := fun i : Fin (n+2) => Fin.cases (sectionOf s ((dest S n).app x)) x.1 i
  have E : ∀ i, S.proj.app (a i) = (dest S n).app x := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact section_end s _
    · exact x.2 j 0
  ⟨a,fun i j => (E i).trans (E j).symm⟩

theorem prefix_zero (x : (nerve S n).el X) :
    (face S n 0).app (prefixPath s x) = x := by
  apply Subtype.ext
  funext j
  change (prefixPath s x).1 (skip n 0 j) = x.1 j
  rw [show skip n 0 j = j.succ by apply Fin.ext; simp [skip]]
  rfl

theorem prefix_face (x : (nerve S (n+1)).el X) (i : ℕ) :
    (face S (n+1) (i+1)).app (prefixPath s x) =
    prefixPath s ((face S n i).app x) := by
  apply Subtype.ext
  funext j
  refine Fin.cases ?_ (fun t => ?_) j
  · change (prefixPath s x).1 (skip (n+1) (i+1) 0) =
      sectionOf s ((dest S n).app ((face S n i).app x))
    rw [dest_face,show skip (n+1) (i+1) 0 = 0 by apply Fin.ext; simp [skip]]
    rfl
  · change (prefixPath s x).1 (skip (n+1) (i+1) t.succ) = x.1 (skip n i t)
    rw [show skip (n+1) (i+1) t.succ = (skip n i t).succ by
      apply Fin.ext; simp only [skip,Fin.val_succ]; split_ifs <;> omega]
    rfl

def contractRow (s : Onto S) (u : Op (nerve S (n+1))) : Op (nerve S n) :=
  fun k x => u k (prefixPath s x)

include s in
theorem horizontal {u : Op (nerve S (n+1))} (h : Degree d u) (g : Normal u)
    (e : alt u = 0) : ∃ v, Degree d v ∧ Normal v ∧ alt v = u := by
  refine ⟨contractRow s u,?_,?_,?_⟩
  · apply Grade.deg (n := d+1) (i := 0) _ rfl
    intro k hk x
    exact h.grade rfl k hk _
  · intro i hi X x _ he
    funext l
    let z := prefixPath s ((nerve S n).res l.get x)
    change u l.length z = 0
    rw [← eval_all u z,g (i+1) (by omega) z (by omega) _]
    · rfl
    · exact congrArg (S.total.res l.get) he
  · funext k x
    have E := congrFun (congrFun e k) (prefixPath s x)
    simp only [alt,Finset.sum_apply,rest,Pi.zero_apply] at E
    rw [Finset.sum_range_succ',prefix_zero] at E
    simp only [prefix_face] at E
    simp only [alt,Finset.sum_apply,rest,contractRow]
    exact add_right_cancel (E.trans (show u k x + u k x = 0 from
      by simpa only [Pi.add_apply,Pi.zero_apply] using congrFun (congrFun (cancel u) k) x).symm)

include s in
theorem augment {u : Op (nerve S 0)} (h : Degree d u) (e : alt u = 0) :
    ∃ v, Degree d v ∧ rest (dest S 0) v = u := by
  refine ⟨fun k x => u k ((diag S 0).app (sectionOf s x)),?_,?_⟩
  · apply Grade.deg (n := d+1) (i := 0) _ rfl
    intro k hk x
    exact h.grade rfl k hk _
  · funext k x
    have E := congrFun (congrFun e k) (prefixPath s x)
    simp only [alt,Finset.sum_apply,rest,Pi.zero_apply,Finset.sum_range_succ,
      Finset.range_zero,Finset.sum_empty,zero_add,prefix_zero] at E
    have H : (face S 0 1).app (prefixPath s x) =
        (diag S 0).app (sectionOf s ((dest S 0).app x)) := by
      apply Subtype.ext
      funext i
      rw [show i = (0 : Fin 1) by omega]
      rfl
    rw [H] at E
    exact (add_left_cancel ((show u k x + u k x = 0 by
      simpa only [Pi.add_apply,Pi.zero_apply] using congrFun (congrFun (cancel u) k) x).trans
        E.symm)).symm

theorem dest_injective (s : Onto S) : Function.Injective (rest (dest S n)) := by
  intro u v e
  funext k x
  have h := congrFun (congrFun e k) ((diag S n).app (sectionOf s x))
  change u k (S.proj.app (sectionOf s x)) = v k (S.proj.app (sectionOf s x)) at h
  rwa [section_end] at h

end Principal

end Barratt.Sym

end

/-! Normalized representatives and normalized primitives. -/
noncomputable section
namespace Barratt.Sym
open AS


namespace Principal
variable {S : Principal} {T U V : Obj} {X Y Z : Type} {n m i j k d r : ℕ}

variable {u v : Op (nerve S n)}

def adjust (u : Op (nerve S n)) (i : ℕ) := u + rest (erase S n i) u

theorem adjust_own (u : Op (nerve S n)) (i : ℕ) : Drops (adjust u i) i := by
  intro X x h e
  rw [adjust,eval_add,eval_rest,same x h e,← sub_two,sub_self]

theorem adjust_prev (h : Drops u j) (g : j < i) : Drops (adjust u i) j := by
  intro X x a b
  rw [adjust,eval_add,h x a b,zero_add,eval_rest]
  apply h _ a
  change x.1 (repeatAt n i _) = x.1 (repeatAt n i _)
  convert b using 2 <;> apply Fin.ext <;> simp only [repeatAt] <;> split <;> omega

theorem normalize_aux (h : Grade r 0 u) (g : Normal (diff u)) (a : k ≤ n) :
    ∃ v, Grade r 0 v ∧ (∀ i < k, Drops v i) ∧ diff v = diff u ∧
       ((∀ i < n, cls (rest (erase S n i) u) = 0) → cls v = cls u) := by
  induction k with
  | zero => exact ⟨u,h,fun i hi => (Nat.not_lt_zero i hi).elim,rfl,fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨v,hv,gv,ev,zv⟩ := ih (by omega)
    refine ⟨adjust v k,hv.add (hv.rest _),?_,?_,?_⟩
    · intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|e
      · exact adjust_own _ _
      · exact adjust_prev (gv i e) e
    · rw [adjust,diff_add,← rest_diff,ev,(g k a).erase a,add_zero]
    · intro e
      have ez : cls (rest (erase S n k) v) = 0 := by
        rw [← res_cls,zv e,res_cls,e _ a]
      rw [adjust,map_add,ez,add_zero,zv e]

theorem normalize (h : Degree r u) (e : diff u = 0)
    (a : ∀ i < n, cls (rest (erase S n i) u) = 0) :
    ∃ v, Degree r v ∧ Normal v ∧ diff v = 0 ∧ cls v = cls u := by
  have g : Normal (diff u) := by rw [e]; intro _ _ _ _ _ _; rfl
  obtain ⟨v,hv,gv,ev,zv⟩ := normalize_aux (h.grade rfl) g (le_refl n)
  exact ⟨v,hv.deg rfl,gv,ev.trans e,zv a⟩

theorem normal_primitive (a : 0 < n) (h : Degree r u) (g : Normal u)
    (z : cls u = 0) : ∃ v, Grade r 0 v ∧ Normal v ∧ diff v = u := by
  obtain ⟨w,hw,_,ew⟩ := Table.red_primitive (clean S n) h (g.red a) z
  obtain ⟨v,hv,gv,ev,_⟩ := normalize_aux hw (ew.symm ▸ g) (le_refl n)
  exact ⟨v,hv,gv,ev.trans ew⟩

end Principal

end Barratt.Sym

end
