module

public import DiskCovering.N23.Configuration
public import DiskCovering.N23.Upper.Cover
import DiskCovering.N23.Lower.Bound
import DiskCovering.Proof.Optimality

namespace DiskCovering.N23
open DiskCovering.Proof (optimalRadius_eq_of_cover_of_no_strict_cover)

/-- The optimal radius for covering the closed unit disk by 23 congruent disks. -/
public theorem optimalRadius_23 : optimalRadius 23 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal Lower.no_strict_cover

end DiskCovering.N23
