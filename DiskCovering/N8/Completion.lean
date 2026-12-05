module

public import DiskCovering.N8.Configuration
import DiskCovering.Proof.Optimality
import DiskCovering.N8.Upper.Cover
import DiskCovering.N8.Lower.Bound

namespace DiskCovering.N8.Completion

public theorem optimality : optimalRadius 8 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover centers_cover no_strict_cover

end DiskCovering.N8.Completion

namespace DiskCovering.N8

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 8 centers radius :=
  centers_cover

/-- The minimum radius for covering the unit disk by 8 congruent disks. -/
public theorem optimalRadius_8 : optimalRadius 8 = radius :=
  Completion.optimality

end DiskCovering.N8
