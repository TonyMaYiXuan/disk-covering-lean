module

public import DiskCovering.N18.Configuration
import DiskCovering.Proof.Optimality
public import DiskCovering.N18.Upper.Cover
import DiskCovering.N18.Lower.Bound

namespace DiskCovering.N18

/-- The minimum radius for covering the unit disk by 18 congruent disks. -/
public theorem optimalRadius_18 : optimalRadius 18 = radius :=
  DiskCovering.Proof.optimalRadius_eq_of_cover_of_no_strict_cover
    covers_optimal Lower.no_strict_cover

end DiskCovering.N18
