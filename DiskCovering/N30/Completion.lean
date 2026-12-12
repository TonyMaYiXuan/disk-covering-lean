module

public import DiskCovering.N30.Configuration
public import DiskCovering.N30.Root.RadiusBounds
import DiskCovering.N30.Lower.Bound
public import DiskCovering.N30.Upper.Cover
import DiskCovering.Proof.Optimality

namespace DiskCovering.N30
open DiskCovering.Proof (optimalRadius_eq_of_cover_of_no_strict_cover)

/-- The radius of the thirty-center configuration is optimal for the unit disk. -/
public theorem optimalRadius_30 : optimalRadius 30 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover covers_optimal Lower.no_strict_cover

end DiskCovering.N30
