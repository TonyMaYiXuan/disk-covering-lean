module

public import DiskCovering.N19.Configuration
import DiskCovering.N19.Upper.Bound

namespace DiskCovering.N19

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 19 centers radius :=
  Upper.centers_cover

end DiskCovering.N19
