module

public import DiskCovering.N11.Configuration
import DiskCovering.N11.Upper.Actual

/-! Unified upper-bound cover entrypoint for 11 disks. -/
namespace DiskCovering.N11

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 11 centers radius :=
  Upper.actual_cover

end DiskCovering.N11
