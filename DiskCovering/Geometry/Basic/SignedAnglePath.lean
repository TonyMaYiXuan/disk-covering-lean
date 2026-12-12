module

public import DiskCovering.Geometry.Basic.SignedAngle

@[expose] public section

/-! Principal turns telescope on a finite path contained in one actual
open half-plane.  No winding or chosen branch is a premise. -/
namespace DiskCovering.Geometry.Basic.SignedAngle

open scoped BigOperators
noncomputable section

theorem turn_sum_of_halfPlane (p : Nat → Point) (w : Point) (m : Nat)
    (hp : ∀ k, k ≤ m → 0 < dot w (p k)) :
    (∑ k ∈ Finset.range m, turn (p k) (p (k + 1))) = turn (p 0) (p m) := by
  revert hp
  induction m with
  | zero =>
      intro hp
      have hh := turn_antisymm_of_halfPlane (hp 0 le_rfl) (hp 0 le_rfl)
      simp only [Finset.sum_range_zero]
      linarith
  | succ m ih =>
      intro hp
      have he := ih (fun k hk => hp k (hk.trans (Nat.le_succ m)))
      rw [Finset.sum_range_succ, he]
      exact turn_add_of_halfPlane (hp 0 (Nat.zero_le _))
        (hp m (Nat.le_succ m)) (hp (m + 1) le_rfl)

end
end DiskCovering.Geometry.Basic.SignedAngle
