module

public import DiskCovering.N16.Configuration
import DiskCovering.Proof.Optimality
import DiskCovering.N16.Upper.Cover
import DiskCovering.N16.Lower.Bound

namespace DiskCovering.N16

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 16 centers radius :=
  Upper.actual_covers

/-- The minimum radius for covering the unit disk by 16 congruent disks. -/
public theorem optimalRadius_16 : optimalRadius 16 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal Classification.no_strict_cover

end DiskCovering.N16
