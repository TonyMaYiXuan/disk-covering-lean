module

public import DiskCovering.N26.Upper.Cover
import DiskCovering.N26.Lower.Bound
import DiskCovering.Proof.Optimality

namespace DiskCovering.N26
open DiskCovering.Proof (optimalRadius_eq_of_cover_of_no_strict_cover)

/-- Optimal covering radius of the unit disk by 26 closed congruent disks. -/
public theorem optimalRadius_26 : optimalRadius 26 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal Lower.no_strict_cover

end DiskCovering.N26
