module

public import DiskCovering.N13.Configuration
import DiskCovering.Proof.Optimality
public import DiskCovering.N13.Upper.Cover
import DiskCovering.N13.Lower.Bound

namespace DiskCovering.N13
open DiskCovering.Proof (optimalRadius_eq_of_cover_of_no_strict_cover)

/-- The minimum radius for covering the unit disk by 13 congruent disks. -/
public theorem optimalRadius_13 : optimalRadius 13 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal Lower.no_strict_cover

end DiskCovering.N13
