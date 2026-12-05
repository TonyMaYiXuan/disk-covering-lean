module

public import DiskCovering.N11.Configuration
import DiskCovering.Proof.Optimality
import DiskCovering.N11.Upper.Cover
import DiskCovering.N11.Lower.Bound

namespace DiskCovering.N11

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 11 centers radius :=
  Upper.actual_cover

/-- The minimum radius for covering the unit disk by 11 congruent disks. -/
public theorem optimalRadius_11 : optimalRadius 11 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal Classification.no_strict_cover

end DiskCovering.N11
