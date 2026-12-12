module

public import DiskCovering.N1.Upper.Cover
import DiskCovering.N1.Lower.Bound
import DiskCovering.Proof.Optimality

namespace DiskCovering.N1
open DiskCovering.Proof (optimalRadius_eq_of_cover_of_no_strict_cover)

/-- The minimum radius for covering the unit disk by one disk. -/
public theorem optimalRadius_1 : optimalRadius 1 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal Lower.no_strict_cover

end DiskCovering.N1
