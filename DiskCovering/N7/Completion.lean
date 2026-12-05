module

public import DiskCovering.N7.Configuration
import DiskCovering.Proof.Optimality
import DiskCovering.N7.Upper.Cover
import DiskCovering.N7.Lower.Bound

namespace DiskCovering.N7.Completion

public theorem optimality : optimalRadius 7 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover actual_cover no_strict_cover

end DiskCovering.N7.Completion

namespace DiskCovering.N7

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 7 centers radius :=
  actual_cover

/-- The minimum radius for covering the unit disk by 7 congruent disks. -/
public theorem optimalRadius_7 : optimalRadius 7 = radius :=
  Completion.optimality

end DiskCovering.N7
