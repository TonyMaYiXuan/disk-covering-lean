module

public import DiskCovering.N6.Upper.Cover
import DiskCovering.N6.Lower.Bound
import DiskCovering.Proof.Optimality

namespace DiskCovering.N6
open DiskCovering.Proof (optimalRadius_eq_of_cover_of_no_strict_cover)

/-- The minimum radius for covering the unit disk by 6 congruent disks. -/
public theorem optimalRadius_6 : optimalRadius 6 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal Lower.no_strict_cover

end DiskCovering.N6
