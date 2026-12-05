module

public import DiskCovering.N9.Configuration
import DiskCovering.Proof.Optimality
import DiskCovering.N9.Upper.Cover
import DiskCovering.N9.Lower.Bound

namespace DiskCovering.N9.Completion

public theorem optimality : optimalRadius 9 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover centers_cover no_strict_cover

end DiskCovering.N9.Completion

namespace DiskCovering.N9

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 9 centers radius :=
  centers_cover

/-- The minimum radius for covering the unit disk by 9 congruent disks. -/
public theorem optimalRadius_9 : optimalRadius 9 = radius :=
  Completion.optimality

end DiskCovering.N9
