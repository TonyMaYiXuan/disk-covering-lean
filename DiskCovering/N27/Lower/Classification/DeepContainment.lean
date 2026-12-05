module

public import DiskCovering.N27.Lower.Classification.OwnerCount
public import DiskCovering.N27.Lower.Classification.CentralBoundary
public import DiskCovering.Geometry.CentralPatch.CentralBlockContainment

@[expose] public section

namespace DiskCovering.N27.Classification.ActualCompetitor

open UnitDiskVoronoi TwoLayerBoundaryCount CentralBarrier CentralRootBlock

noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

/-- The common central-block theorem applies whenever the actual interior
count is less than four more than the actual root-block count. -/
theorem all_deep_in_block_of_count
    (hcount : C.nonowners.card < C.block.card + 4) :
    deepSites C.centers ⊆ C.block := by
  exact all_deep_in_originalBlock C.prepared.normalizedCover
    C.prepared.private_points C.root hcount

theorem all_deep_in_block_of_fifteen_le (hb : 15 ≤ C.owners.card) :
    deepSites C.centers ⊆ C.block := by
  apply C.all_deep_in_block_of_count
  have hsum : C.owners.card + C.nonowners.card = C.siteCount :=
    boundary_card_add_interior_card C.centers
  have hbudget := C.prepared.within_budget
  change C.siteCount ≤ 27 at hbudget
  have hblock := C.block_card_ge_nine
  omega

/-- Ten block sites suffice even when there are only fourteen owners. -/
theorem all_deep_in_block_of_ten (hblock : 10 ≤ C.block.card) :
    deepSites C.centers ⊆ C.block := by
  apply C.all_deep_in_block_of_count
  have hb := C.owners_range.1
  have hsum : C.owners.card + C.nonowners.card = C.siteCount :=
    boundary_card_add_interior_card C.centers
  have hbudget := C.prepared.within_budget
  change C.siteCount ≤ 27 at hbudget
  omega

/-- Nine actual shell sites and a deep root give the block size needed
to cover the fourteen-owner, nine-shell branch. -/
theorem all_deep_in_block_of_nine_shell (hk : 9 ≤ C.interfaceShell.card) :
    deepSites C.centers ⊆ C.block := by
  apply C.all_deep_in_block_of_ten
  have hblock := C.interfaceShell_add_deep
  have hdeep := C.blockDeep_pos
  omega

def boundary_of_fifteen_le (hb : 15 ≤ C.owners.card) :
    CentralPatchBoundary.Data C.centers C.block :=
  C.centralBoundary (C.all_deep_in_block_of_fifteen_le hb)

def boundary_of_nine_shell (hk : 9 ≤ C.interfaceShell.card) :
    CentralPatchBoundary.Data C.centers C.block :=
  C.centralBoundary (C.all_deep_in_block_of_nine_shell hk)

end
end DiskCovering.N27.Classification.ActualCompetitor
