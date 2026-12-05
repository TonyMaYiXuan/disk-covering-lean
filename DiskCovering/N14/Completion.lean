module

public import DiskCovering.N14.Configuration
import DiskCovering.N14.Upper.Cover
import DiskCovering.N14.Lower.Bound
import DiskCovering.Proof.Optimality

namespace DiskCovering.N14

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 14 centers radius :=
  Upper.upperGoal

/-- The minimum radius for covering the unit disk by 14 congruent disks. -/
public theorem optimalRadius_14 : optimalRadius 14 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal Lower.lowerGoal

end DiskCovering.N14
