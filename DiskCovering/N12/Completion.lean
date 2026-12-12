module

public import DiskCovering.N12.Configuration
import DiskCovering.Proof.Optimality
public import DiskCovering.N12.Upper.Cover
import DiskCovering.N12.Lower.Bound

namespace DiskCovering.N12
open DiskCovering.Proof (optimalRadius_eq_of_cover_of_no_strict_cover)

/-- The minimum radius for covering the unit disk by 12 congruent disks. -/
public theorem optimalRadius_12 : optimalRadius 12 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal Lower.no_strict_cover

end DiskCovering.N12
