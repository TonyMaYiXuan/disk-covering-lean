module

public import DiskCovering.N16.Configuration
import DiskCovering.N16.Upper.ActualCheck

/-! Unified upper-bound cover entrypoint for 16 disks. -/
namespace DiskCovering.N16

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 16 centers radius :=
  Upper.actual_covers

end DiskCovering.N16
