module

public import DiskCovering.N25.Configuration
public import DiskCovering.N25.Upper.Cover
import DiskCovering.N25.Lower.Bound
import DiskCovering.Proof.Optimality

namespace DiskCovering.N25
open DiskCovering.Proof (optimalRadius_eq_of_cover_of_no_strict_cover)

/-- The minimum radius for covering the unit disk by 25 congruent disks. -/
public theorem optimalRadius_25 : optimalRadius 25 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal Lower.no_strict_cover

end DiskCovering.N25
