module

public import DiskCovering.N28.Configuration
import DiskCovering.N28.Upper.MeshCover

namespace DiskCovering.N28

/-- The exact centers cover the closed unit disk at the certified radius. -/
public theorem covers_optimal : covers 28 centers radius :=
  Upper.upper_cover

end DiskCovering.N28

/-! Unified upper-bound cover entrypoint for 28 disks. -/
