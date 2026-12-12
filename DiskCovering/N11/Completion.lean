module

public import DiskCovering.N11.Configuration
import DiskCovering.Proof.Optimality
public import DiskCovering.N11.Upper.Cover
import DiskCovering.N11.Lower.Bound

namespace DiskCovering.N11
open DiskCovering.Proof (optimalRadius_eq_of_cover_of_no_strict_cover)

/-- The minimum radius for covering the unit disk by 11 congruent disks. -/
public theorem optimalRadius_11 : optimalRadius 11 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal Lower.no_strict_cover

end DiskCovering.N11
