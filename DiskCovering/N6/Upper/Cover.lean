module

public import DiskCovering.N6.Configuration
import DiskCovering.N6.Upper.Actual

namespace DiskCovering.N6

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 6 centers radius :=
  Upper.centers_cover

end DiskCovering.N6
