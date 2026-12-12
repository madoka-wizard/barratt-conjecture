import Barratt.Paper.Theorem

/-! The second smash factor is connected. Even restricting Barratt's
bound to double suspensions of this particular Moore smash type fails. -/
noncomputable section
namespace Barratt.Paper

open scoped unitInterval
open Characteristic HopfCone

theorem plane_pathConnected : PathConnectedSpace HP2.carrier := by
  have join (x : HP2.carrier) : Joined x (top (1,base7)) := by
    obtain ⟨⟨t,q⟩,rfl⟩ := top_surjective x
    let r : Path (0 : I) (unitInterval.symm t) :=
      (Path.id.map (f := fun s : I => s * unitInterval.symm t)
        (by fun_prop)).cast (by simp) (by simp)
    let p : Path t (1:I) := (r.symm.map (f := unitInterval.symm)
      (by fun_prop)).cast (by simp) (by simp)
    exact ⟨(p.map (f := fun u => top (u,q)) (by fun_prop)).cast rfl (top_one base7 q)⟩
  exact ⟨⟨HP2.pt⟩,fun x y => (join x).trans (join y).symm⟩

/-- A special case of the proposed bound, restricted to smash products
of the fixed Moore space with a connected space. -/
def SmashBound : Prop :=
  ∀ (D B : Based), ConnectedSpace D.carrier → ConnectedSpace B.carrier →
    ∀ e : B.sus.sus.carrier ≃ₜ (P21.smash D).carrier,
      e B.sus.sus.pt = (P21.smash D).pt → IdentityOrder B.sus 4 →
        ∀ z : HomotopyGroup.Pi 102 (P21.smash D).carrier (P21.smash D).pt, z ^ 8 = 1

theorem smash_refutation : ¬ SmashBound := by
  intro h
  letI := plane_pathConnected
  letI := Z_pathConnected
  exact eight_nonzero (h HP2 Z inferInstance inferInstance homeo homeo_base identity_exact x)

end Barratt.Paper
