module

public import DiskCovering.N27.Lower.Classification.CentralBlock
public import DiskCovering.N27.Lower.BoundaryCount

@[expose] public section

namespace DiskCovering.N27.Classification.ActualCompetitor

open UnitDiskVoronoi TwoLayerBoundaryCount

noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

theorem owners_range : 14 ≤ C.owners.card ∧ C.owners.card ≤ 18 := by
  let _ : NeZero C.siteCount := ⟨ne_of_gt C.prepared.positive⟩
  exact BoundaryCount.boundaryOwners_range C.prepared.within_budget
    C.prepared.cover C.below_upper

theorem nonowners_ge_nine : 9 ≤ C.nonowners.card :=
  BoundaryCount.interiorSites_ge_nine C.prepared.cover C.below_upper

theorem block_card_ge_nine : 9 ≤ C.block.card :=
  BoundaryCount.nine_le_of_cover_lt_43_div_100 C.autonomous_block_cover
    C.central_ratio_lt

end
end DiskCovering.N27.Classification.ActualCompetitor
