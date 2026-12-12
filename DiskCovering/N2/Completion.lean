module

public import DiskCovering.N2.Upper.Cover
import DiskCovering.N2.Lower.Bound
import DiskCovering.Proof.Optimality

namespace DiskCovering.N2
open DiskCovering.Proof (optimalRadius_eq_of_cover_of_no_strict_cover)

/-- The minimum radius for covering the unit disk by two congruent disks. -/
public theorem optimalRadius_2 : optimalRadius 2 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal Lower.no_strict_cover

end DiskCovering.N2
