module

public import DiskCovering.N21.Configuration
import DiskCovering.Proof.Optimality
import DiskCovering.N21.Upper.Cover
import DiskCovering.N21.Lower.Bound

namespace DiskCovering.N21.Completion

public theorem optimality : optimalRadius 21 = radius :=
  optimalRadius_eq_of_cover_of_no_strict_cover Upper.Mesh.actual_covers Classification.no_strict_cover

end DiskCovering.N21.Completion

namespace DiskCovering.N21

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 21 centers radius :=
  Upper.Mesh.actual_covers

/-- The minimum radius for covering the unit disk by 21 congruent disks. -/
public theorem optimalRadius_21 : optimalRadius 21 = radius :=
  Completion.optimality

end DiskCovering.N21
