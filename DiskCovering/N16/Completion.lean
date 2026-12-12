module

public import DiskCovering.N16.Configuration
import DiskCovering.Proof.Optimality
public import DiskCovering.N16.Upper.Cover
import DiskCovering.N16.Lower.Bound

namespace DiskCovering.N16
open DiskCovering.Proof (optimalRadius_eq_of_cover_of_no_strict_cover)

/-- The minimum radius for covering the unit disk by 16 congruent disks. -/
public theorem optimalRadius_16 : optimalRadius 16 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal Lower.no_strict_cover

end DiskCovering.N16
