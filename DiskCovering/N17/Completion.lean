module

public import DiskCovering.N17.Configuration
import DiskCovering.Proof.Optimality
public import DiskCovering.N17.Upper.Cover
import DiskCovering.N17.Lower.Bound

namespace DiskCovering.N17

/-- The minimum radius for covering the unit disk by 17 congruent disks. -/
public theorem optimalRadius_17 : optimalRadius 17 = radius :=
  DiskCovering.Proof.optimalRadius_eq_of_cover_of_no_strict_cover
    covers_optimal Lower.no_strict_cover

end DiskCovering.N17
