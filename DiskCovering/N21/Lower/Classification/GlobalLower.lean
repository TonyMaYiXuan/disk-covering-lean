module

public import DiskCovering.N21.Lower.Classification.BranchInterface
public import DiskCovering.N21.Lower.Classification.AllBranches

@[expose] public section

namespace DiskCovering.N21.Lower.Classification
open DiskCovering.Proof (NoStrictCover lower_bound_of_no_strict_cover)

noncomputable section

theorem boundary12 : ProofInterface.Boundary12Goal := by
  intro D C hB
  exact C.b12_impossible ProofInterface.radius_le_upperRadius hB

theorem boundary13 : ProofInterface.Boundary13Goal := by
  intro D C hB
  exact C.b13_radius_le ProofInterface.radius_le_upperRadius hB

theorem boundary14 : ProofInterface.Boundary14Goal := by
  intro D C hB
  exact C.b14_impossible ProofInterface.radius_le_upperRadius hB

/-- Exclude every strict competitor at the same root as the actual cover. -/
theorem no_strict_cover : NoStrictCover 21 radius :=
  fun _ _ hc hs =>
    ProofInterface.no_strict_cover_of_branches boundary12 boundary13 boundary14 hc hs

theorem lower_bound : ∀ s : ℝ, feasible 21 s → radius ≤ s :=
  fun _ hs => lower_bound_of_no_strict_cover no_strict_cover hs

end
end DiskCovering.N21.Lower.Classification
