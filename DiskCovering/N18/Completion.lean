module

public import DiskCovering.N18.Configuration
import DiskCovering.Proof.Optimality
import DiskCovering.N18.Upper.Cover
import DiskCovering.N18.Lower.Bound

namespace DiskCovering.N18

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 18 centers radius :=
  covers_centers

/-- The minimum radius for covering the unit disk by 18 congruent disks. -/
public theorem optimalRadius_18 : optimalRadius 18 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal Classification.no_strict_cover

end DiskCovering.N18
