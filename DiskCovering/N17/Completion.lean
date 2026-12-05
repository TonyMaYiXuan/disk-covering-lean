module

public import DiskCovering.N17.Configuration
import DiskCovering.Proof.Optimality
import DiskCovering.N17.Upper.Cover
import DiskCovering.N17.Lower.Bound

namespace DiskCovering.N17.Completion

public theorem optimality : optimalRadius 17 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover construction_covers Classification.no_strict_cover

end DiskCovering.N17.Completion

namespace DiskCovering.N17

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 17 centers radius :=
  construction_covers

/-- The minimum radius for covering the unit disk by 17 congruent disks. -/
public theorem optimalRadius_17 : optimalRadius 17 = radius :=
  Completion.optimality

end DiskCovering.N17
