module

public import DiskCovering.N5.Upper.Cover
import DiskCovering.N5.Lower.Bound
import DiskCovering.Proof.Optimality

namespace DiskCovering.N5
open DiskCovering.Proof (optimalRadius_eq_of_cover_of_no_strict_cover)

/-- The minimum radius for covering the unit disk by 5 congruent disks. -/
public theorem optimalRadius_5 : optimalRadius 5 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal Lower.no_strict_cover

end DiskCovering.N5
