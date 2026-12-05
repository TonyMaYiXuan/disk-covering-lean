module

public import DiskCovering.N26.Configuration
import DiskCovering.N26.Upper.Cover
import DiskCovering.N26.Lower.Bound
import DiskCovering.Proof.Optimality

namespace DiskCovering.N26

/-- Compose the same-root upper and the explicit geometric branch providers.
    The independent twenty-five-site proof applies at the comparison cap. -/
private theorem optimality_of_geometric_branches (upper : covers 26 centers radius)
    (cap : radius ≤ workingUpper) (minimal : NoStrictCover 25 workingUpper)
    (branches : Classification.BranchBounds radius) : optimalRadius 26 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover upper
    (Classification.no_strict_cover_of_branches cap minimal branches)

private theorem optimality_of_isolation_and_lower (isolated : ∃! x, Root.IsRoot x)
    (cap : radius ≤ workingUpper) (minimal : NoStrictCover 25 workingUpper)
    (branches : Classification.BranchBounds radius) : optimalRadius 26 = radius :=
  optimality_of_geometric_branches (Upper.covers_of_isolation isolated) cap minimal branches

/-- The concrete isolated configuration supplies both the closed upper and its working cap. -/
private theorem optimality_of_minimality_and_branches (minimal : NoStrictCover 25 workingUpper)
    (branches : Classification.BranchBounds radius) : optimalRadius 26 = radius :=
  optimality_of_geometric_branches configuration_covers radius_le_workingUpper minimal branches

private theorem optimalRadius_le_radius : optimalRadius 26 ≤ radius :=
  csInf_le (feasible_bddBelow 26) radius_feasible

private theorem optimality_of_shell_exclusions
    (s : Classification.ShellBounds radius radius_le_workingUpper) : optimalRadius 26 = radius :=
  optimality_of_minimality_and_branches Minimality.noStrictCover_twenty_five s.toBranchBounds

/-- The explicit 26 centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 26 centers radius := configuration_covers

/-- Optimal covering radius of the unit disk by 26 closed congruent disks. -/
public theorem optimalRadius_26 : optimalRadius 26 = radius :=
  optimality_of_shell_exclusions Classification.shellBounds

end DiskCovering.N26
