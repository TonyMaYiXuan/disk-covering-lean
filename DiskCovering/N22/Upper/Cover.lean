module

public import DiskCovering.N22.Configuration
import DiskCovering.N22.Upper.Coverage

namespace DiskCovering.N22

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 22 centers radius :=
  Upper.covers22

end DiskCovering.N22
