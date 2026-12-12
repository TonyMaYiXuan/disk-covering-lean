module

public import DiskCovering.N14.Configuration
import DiskCovering.Proof.Optimality
public import DiskCovering.N14.Upper.Cover
import DiskCovering.N14.Lower.Bound

namespace DiskCovering.N14
open DiskCovering.Proof (optimalRadius_eq_of_cover_of_no_strict_cover)

/-- The minimum radius for covering the unit disk by 14 congruent disks. -/
public theorem optimalRadius_14 : optimalRadius 14 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal Lower.no_strict_cover

end DiskCovering.N14
