module

public import DiskCovering.N14.Configuration
import DiskCovering.N14.Upper.Actual

/-! Unified upper-bound cover entrypoint for 14 disks. -/
namespace DiskCovering.N14

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 14 centers radius :=
  Upper.upperGoal

end DiskCovering.N14
