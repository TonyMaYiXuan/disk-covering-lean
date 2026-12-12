module

public import DiskCovering.N24.Configuration
public import DiskCovering.N24.Upper.Cover
import DiskCovering.N24.Lower.Bound
import DiskCovering.Proof.Optimality

namespace DiskCovering.N24
open DiskCovering.Proof (optimalRadius_eq_of_cover_of_no_strict_cover)

/-- The minimum radius for covering the unit disk by 24 congruent disks. -/
public theorem optimalRadius_24 : optimalRadius 24 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal Lower.no_strict_cover

end DiskCovering.N24
