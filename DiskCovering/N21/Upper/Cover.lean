module

public import DiskCovering.N21.Configuration
import DiskCovering.N21.Upper.Actual

namespace DiskCovering.N21

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 21 centers radius :=
  Upper.Mesh.actual_covers

end DiskCovering.N21
