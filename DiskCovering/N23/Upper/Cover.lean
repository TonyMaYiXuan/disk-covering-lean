module

public import DiskCovering.N23.Configuration
import DiskCovering.N23.Upper.Actual

/-! Unified upper-bound cover entrypoint for 23 disks. -/
namespace DiskCovering.N23

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 23 centers radius :=
  Upper.covers_exactRoot

end DiskCovering.N23
