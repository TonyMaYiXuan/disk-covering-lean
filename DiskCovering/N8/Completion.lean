module

public import DiskCovering.N8.Upper.Cover
import DiskCovering.N8.Lower.Bound
import DiskCovering.Proof.Optimality

namespace DiskCovering.N8
open DiskCovering.Proof (optimalRadius_eq_of_cover_of_no_strict_cover)

/-- The minimum radius for covering the unit disk by 8 congruent disks. -/
public theorem optimalRadius_8 : optimalRadius 8 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal Lower.no_strict_cover

end DiskCovering.N8
