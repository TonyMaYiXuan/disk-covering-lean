module

public import DiskCovering.N20.Configuration
import DiskCovering.Proof.Optimality
public import DiskCovering.N20.Upper.Cover
import DiskCovering.N20.Lower.Bound

namespace DiskCovering.N20

/-- The minimum radius for covering the unit disk by 20 congruent disks. -/
public theorem optimalRadius_20 : optimalRadius 20 = radius :=
  DiskCovering.Proof.optimalRadius_eq_of_cover_of_no_strict_cover
    covers_optimal Lower.no_strict_cover

end DiskCovering.N20
