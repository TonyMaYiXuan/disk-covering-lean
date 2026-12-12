module

public import DiskCovering.N20.Configuration
import DiskCovering.N20.Upper.Actual

namespace DiskCovering.N20

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 20 centers radius :=
  Upper.centers_cover

end DiskCovering.N20
