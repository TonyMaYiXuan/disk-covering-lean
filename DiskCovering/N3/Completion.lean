module

public import DiskCovering.N3.Upper.Cover
import DiskCovering.N3.Lower.Bound
import DiskCovering.Proof.Optimality

namespace DiskCovering.N3
open DiskCovering.Proof (optimalRadius_eq_of_cover_of_no_strict_cover)

/-- The minimum radius for covering the unit disk by three congruent disks. -/
public theorem optimalRadius_3 : optimalRadius 3 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal Lower.no_strict_cover

end DiskCovering.N3
