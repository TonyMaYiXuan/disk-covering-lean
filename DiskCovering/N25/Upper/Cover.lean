module

public import DiskCovering.N25.Configuration
import DiskCovering.N25.Upper.Actual

/-! Unified upper-bound cover entrypoint for 25 disks. -/
namespace DiskCovering.N25

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 25 centers radius :=
  Upper.upper_cover

end DiskCovering.N25
