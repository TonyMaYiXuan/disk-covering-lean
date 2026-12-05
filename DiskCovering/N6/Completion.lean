module

public import DiskCovering.N6.Configuration
import DiskCovering.N6.Upper.Cover
import DiskCovering.N6.Lower.Bound
import DiskCovering.Proof.Optimality

namespace DiskCovering.N6

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 6 centers radius :=
  Upper.centers_cover

/-- The minimum radius for covering the unit disk by 6 congruent disks. -/
public theorem optimalRadius_6 : optimalRadius 6 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal Lower.no_strict_cover

end DiskCovering.N6
