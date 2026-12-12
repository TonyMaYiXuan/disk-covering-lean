module

public import DiskCovering.N7.Configuration
import DiskCovering.N7.Upper.ConfigurationBinding

namespace DiskCovering.N7

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 7 centers radius :=
  Upper.actual_cover

end DiskCovering.N7
