module

public import DiskCovering.N19.Configuration
import DiskCovering.Proof.Optimality
import DiskCovering.N19.Upper.Cover
import DiskCovering.N19.Lower.Bound

namespace DiskCovering.N19

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 19 centers radius :=
  centers_cover

/-- The minimum radius for covering the unit disk by 19 congruent disks. -/
public theorem optimalRadius_19 : optimalRadius 19 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal Classification.no_strict_cover

end DiskCovering.N19
