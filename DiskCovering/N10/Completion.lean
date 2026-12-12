module

public import DiskCovering.N10.Upper.Cover
import DiskCovering.N10.Lower.Bound
import DiskCovering.Proof.Optimality

namespace DiskCovering.N10
open DiskCovering.Proof (optimalRadius_eq_of_cover_of_no_strict_cover)

/-- The minimum radius for covering the unit disk by 10 congruent disks. -/
public theorem optimalRadius_10 : optimalRadius 10 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal Lower.no_strict_cover

end DiskCovering.N10
