module

public import DiskCovering.N17.Configuration
import DiskCovering.N17.Upper.Construction

namespace DiskCovering.N17

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 17 centers radius :=
  Upper.construction_covers

end DiskCovering.N17
