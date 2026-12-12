import Barratt.AS.Unroll

/-! Working with suspension coordinates of a continuous family.
A chosen coordinate lift is discontinuous in general. Its graph of
all possible values projects by a quotient map. -/
noncomputable section
namespace Barratt
open Function Topology AS
open scoped unitInterval

namespace Meridian

variable {A : Based} {T U : Type} [TopologicalSpace T] [TopologicalSpace U]

def pick (A : Based) := surjInv (sus_collapse A).onto

theorem pick_eq (x : A.sus.carrier) : A.meridian (pick A x) = x :=
  surjInv_eq (sus_collapse A).onto x

theorem unique {x : A.sus.carrier} {r : I} {y : A.carrier}
    (h : x = A.meridian (r,y)) (e : x ≠ A.sus.pt) : pick A x = (r,y) :=
  ((sus_collapse A).off _ _ ((pick_eq _).trans h)).resolve_left (fun g =>
    e ((pick_eq _).symm.trans g))

def graph (f : C(T,A.sus.carrier)) :=
  {z : T × (I × A.carrier) | f z.1 = A.meridian z.2}

theorem graph_quotient [CompactSpace A.carrier] [T2Space A.carrier] (f : C(T,A.sus.carrier)) :
    IsQuotientMap (fun z : graph (A := A) f => z.val.1) := by
  letI := A.sus_t2
  have hc : IsClosed (graph (A := A) f) :=
    isClosed_eq (f.continuous.comp continuous_fst) (A.meridian.continuous.comp continuous_snd)
  have he := (isProperMap_fst_of_compactSpace (X := T)).comp hc.isProperMap_subtypeVal
  exact he.isClosedMap.isQuotientMap he.continuous
    (fun x => ⟨⟨(x,pick A (f x)),(pick_eq _).symm⟩,rfl⟩)

theorem continuous [CompactSpace A.carrier] [T2Space A.carrier] (f : C(T,A.sus.carrier))
    {g : T → U} (h : Continuous (fun z : graph (A := A) f => g z.val.1)) : Continuous g :=
  (graph_quotient f).continuous_iff.mpr h

end Meridian
end Barratt
