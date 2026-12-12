module

public import DiskCovering.N27.Configuration
import DiskCovering.N27.Upper.MeshCover

namespace DiskCovering.N27

/-- The actual centers cover the closed unit disk at the target radius. -/
public theorem covers_optimal : covers 27 centers radius :=
  Upper.covers_exactRoot

end DiskCovering.N27

/-! Unified upper-bound cover entrypoint for 27 disks. -/
