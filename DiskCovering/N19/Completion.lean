module

public import DiskCovering.N19.Configuration
import DiskCovering.Proof.Optimality
public import DiskCovering.N19.Upper.Cover
import DiskCovering.N19.Lower.Bound

namespace DiskCovering.N19

/-- The minimum radius for covering the unit disk by 19 congruent disks. -/
public theorem optimalRadius_19 : optimalRadius 19 = radius :=
  DiskCovering.Proof.optimalRadius_eq_of_cover_of_no_strict_cover
    covers_optimal Lower.no_strict_cover

end DiskCovering.N19
