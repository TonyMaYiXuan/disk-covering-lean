module

public import DiskCovering.N29.Upper.Cover
import DiskCovering.N29.Lower.Bound
import DiskCovering.Proof.Optimality

@[expose] public section

namespace DiskCovering.N29
open DiskCovering.Proof (optimalRadius_eq_of_cover_of_no_strict_cover)

/-- The exact minimum radius of a covering of the closed unit disk by 29 congruent disks. -/
public theorem optimalRadius_29 : optimalRadius 29 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal Lower.no_strict_cover

end DiskCovering.N29
