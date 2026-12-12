module

public import DiskCovering.N7.Upper.Cover
import DiskCovering.N7.Lower.Bound
import DiskCovering.Proof.Optimality

namespace DiskCovering.N7
open DiskCovering.Proof (optimalRadius_eq_of_cover_of_no_strict_cover)

/-- The minimum radius for covering the unit disk by 7 congruent disks. -/
public theorem optimalRadius_7 : optimalRadius 7 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal Lower.no_strict_cover

end DiskCovering.N7
