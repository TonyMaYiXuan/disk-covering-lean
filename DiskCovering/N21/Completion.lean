module

public import DiskCovering.N21.Configuration
import DiskCovering.Proof.Optimality
public import DiskCovering.N21.Upper.Cover
import DiskCovering.N21.Lower.Bound

namespace DiskCovering.N21

/-- The minimum radius for covering the unit disk by 21 congruent disks. -/
public theorem optimalRadius_21 : optimalRadius 21 = radius :=
  DiskCovering.Proof.optimalRadius_eq_of_cover_of_no_strict_cover
    covers_optimal Lower.no_strict_cover

end DiskCovering.N21
