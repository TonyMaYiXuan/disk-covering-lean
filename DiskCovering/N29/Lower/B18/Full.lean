module

public import DiskCovering.N29.Lower.B18.LowDegree
meta import DiskCovering.N29.Lower.B18.LowDegree

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen
open DiskCovering.N29.Lower.Classification.TenInnerRadial

private theorem outer_checked : fixedRun outerCap outerDomain 24 = true := by
  native_decide

private theorem shell_checked : fixedRun fixedCap fixedDomain 24 = true := by
  native_decide

private theorem near_checked : nearRun nearDomain distanceDomain 32 = true := by
  native_decide

/-- Assemble the three independently reflected capacity bounds on the original domain. -/
theorem all_six_neighbor_checks : SixNeighborChecks := by
  unfold SixNeighborChecks
  exact ⟨outer_checked, shell_checked, near_checked⟩

end DiskCovering.N29.Lower.B18.Classification.Eighteen
