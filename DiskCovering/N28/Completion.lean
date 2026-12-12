module

public import DiskCovering.N28.Upper.Cover
import DiskCovering.N28.Lower.Bound
import DiskCovering.Proof.Optimality

namespace DiskCovering.N28
open DiskCovering.Proof (optimalRadius_eq_of_cover_of_no_strict_cover)

/-- The minimum covering radius of 28 congruent disks. -/
public theorem optimalRadius_28 : optimalRadius 28 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal Lower.no_strict_cover

end DiskCovering.N28
