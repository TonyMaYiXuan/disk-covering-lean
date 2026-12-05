module

public import DiskCovering.N10.Configuration
import DiskCovering.Proof.Optimality
import DiskCovering.N10.Upper.Cover
import DiskCovering.N10.Lower.Bound

namespace DiskCovering.N10.Completion

public theorem optimality : optimalRadius 10 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover centers_cover no_strict_cover

end DiskCovering.N10.Completion

namespace DiskCovering.N10

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 10 centers radius :=
  centers_cover

/-- The minimum radius for covering the unit disk by 10 congruent disks. -/
public theorem optimalRadius_10 : optimalRadius 10 = radius :=
  Completion.optimality

end DiskCovering.N10
