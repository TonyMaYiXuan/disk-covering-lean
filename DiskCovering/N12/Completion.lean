module

public import DiskCovering.N12.Configuration
import DiskCovering.N12.Upper.Cover
import DiskCovering.N12.Lower.Bound
import DiskCovering.Proof.Optimality

namespace DiskCovering.N12

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 12 centers radius :=
  actual_cover

/-- The minimum radius for covering the unit disk by 12 congruent disks. -/
public theorem optimalRadius_12 : optimalRadius 12 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal no_strict_cover

end DiskCovering.N12
