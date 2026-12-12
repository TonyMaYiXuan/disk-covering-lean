module

public import DiskCovering.N13.Configuration
import DiskCovering.N13.Upper.OptimalCover

/-! Unified upper-bound cover entrypoint for 13 disks. -/
namespace DiskCovering.N13

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 13 centers radius :=
  Upper.covers_optimal

end DiskCovering.N13
