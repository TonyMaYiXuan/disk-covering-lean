module

public import DiskCovering.N15.Configuration
import DiskCovering.N15.Upper.Coverage

/-! Unified upper-bound cover entrypoint for 15 disks. -/
namespace DiskCovering.N15

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 15 centers radius :=
  Upper.covers_centers

end DiskCovering.N15
