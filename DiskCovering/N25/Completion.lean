module

public import DiskCovering.N25.Configuration
import DiskCovering.Proof.Optimality
import DiskCovering.N25.Upper.Cover
import DiskCovering.N25.Lower.Bound

namespace DiskCovering.N25.Completion

public theorem optimality : optimalRadius 25 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover upper_cover Classification.GlobalLower.no_strict_cover

end DiskCovering.N25.Completion

namespace DiskCovering.N25

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 25 centers radius := upper_cover

/-- The minimum radius for covering the unit disk by 25 congruent disks. -/
public theorem optimalRadius_25 : optimalRadius 25 = radius := Completion.optimality

end DiskCovering.N25
