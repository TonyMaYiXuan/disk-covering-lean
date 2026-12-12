module

public import DiskCovering.N15.Configuration
import DiskCovering.Proof.Optimality
public import DiskCovering.N15.Upper.Cover
import DiskCovering.N15.Lower.Bound

namespace DiskCovering.N15
open DiskCovering.Proof (optimalRadius_eq_of_cover_of_no_strict_cover)

/-- The minimum radius for covering the unit disk by 15 congruent disks. -/
public theorem optimalRadius_15 : optimalRadius 15 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal Lower.no_strict_cover

end DiskCovering.N15
