module

public import DiskCovering.N27.Upper.Cover
import DiskCovering.N27.Lower.Bound
import DiskCovering.Proof.Optimality

namespace DiskCovering.N27
open DiskCovering.Proof (optimalRadius_eq_of_cover_of_no_strict_cover)

/-- The minimum covering radius of 27 congruent disks. -/
public theorem optimalRadius_27 : optimalRadius 27 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal Lower.no_strict_cover

end DiskCovering.N27
