module

public import DiskCovering.N18.Configuration
import DiskCovering.N18.Upper.Covering

namespace DiskCovering.N18

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 18 centers radius :=
  Upper.covers_centers

end DiskCovering.N18
