module

public import DiskCovering.N24.Configuration
import DiskCovering.Proof.Optimality
import DiskCovering.N24.Upper.Cover
import DiskCovering.N24.Lower.Bound

namespace DiskCovering.N24.Completion

public theorem optimality : optimalRadius 24 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover Upper.covers_actual Classification.no_strict_cover_24

end DiskCovering.N24.Completion

namespace DiskCovering.N24

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 24 centers radius := Upper.covers_actual

/-- The minimum radius for covering the unit disk by 24 congruent disks. -/
public theorem optimalRadius_24 : optimalRadius 24 = radius := Completion.optimality

end DiskCovering.N24
