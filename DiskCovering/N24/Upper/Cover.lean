module

public import DiskCovering.N24.Configuration
import DiskCovering.N24.Upper.Actual

/-! Unified upper-bound cover entrypoint for 24 disks. -/
namespace DiskCovering.N24

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 24 centers radius :=
  Upper.covers_actual

end DiskCovering.N24
