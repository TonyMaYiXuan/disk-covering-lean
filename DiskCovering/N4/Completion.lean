module

public import DiskCovering.N4.Upper.Cover
import DiskCovering.N4.Lower.Bound
import DiskCovering.Proof.Optimality

namespace DiskCovering.N4
open DiskCovering.Proof (optimalRadius_eq_of_cover_of_no_strict_cover)

/-- The minimum radius for covering the unit disk by four congruent disks. -/
public theorem optimalRadius_4 : optimalRadius 4 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal Lower.no_strict_cover

end DiskCovering.N4
