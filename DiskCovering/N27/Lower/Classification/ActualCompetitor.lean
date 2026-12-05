module

public import DiskCovering.N27.Lower.Classification.OwnerCount
public import DiskCovering.N27.Lower.Classification.OwnerCycle

@[expose] public section

/-!
Compatibility entry for the actual competitor.  All geometry below uses the
single prepared cover and the physical labels from `Competitor.lean`.
The owner cycle and root block are the already established baseline objects.
-/
namespace DiskCovering.N27.Classification.ActualCompetitor

open UnitDiskVoronoi
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

theorem owner_nonowner_partition : C.owners.card + C.nonowners.card = C.siteCount :=
  TwoLayerBoundaryCount.boundary_card_add_interior_card C.centers

theorem actual_budget : C.owners.card + C.nonowners.card ≤ 27 := by
  rw [C.owner_nonowner_partition]
  exact C.prepared.within_budget

theorem actual_block_size : 9 ≤ C.interfaceShell.card + C.blockDeep.card := by
  rw [C.interfaceShell_add_deep]
  exact C.block_card_ge_nine

end
end DiskCovering.N27.Classification.ActualCompetitor
