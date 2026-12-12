module

public import DiskCovering.N12.Configuration
import DiskCovering.N12.Upper.Actual

/-! Unified upper-bound cover entrypoint for 12 disks. -/
namespace DiskCovering.N12

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 12 centers radius :=
  Upper.actual_cover

end DiskCovering.N12
