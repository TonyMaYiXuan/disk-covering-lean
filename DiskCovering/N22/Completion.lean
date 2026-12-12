module

public import DiskCovering.N22.Configuration
import DiskCovering.Proof.Optimality
public import DiskCovering.N22.Upper.Cover
import DiskCovering.N22.Lower.Bound

namespace DiskCovering.N22

/-- The minimum radius for covering the unit disk by 22 congruent disks. -/
public theorem optimalRadius_22 : optimalRadius 22 = radius :=
  DiskCovering.Proof.optimalRadius_eq_of_cover_of_no_strict_cover
    covers_optimal Lower.no_strict_cover

end DiskCovering.N22
