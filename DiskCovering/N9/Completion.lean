module

public import DiskCovering.N9.Upper.Cover
import DiskCovering.N9.Lower.Bound
import DiskCovering.Proof.Optimality

namespace DiskCovering.N9
open DiskCovering.Proof (optimalRadius_eq_of_cover_of_no_strict_cover)

/-- The minimum radius for covering the unit disk by 9 congruent disks. -/
public theorem optimalRadius_9 : optimalRadius 9 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal Lower.no_strict_cover

end DiskCovering.N9
