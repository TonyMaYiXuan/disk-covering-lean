module

public import DiskCovering.N26.Configuration
import DiskCovering.N26.Upper.Actual

namespace DiskCovering.N26

public theorem covers_optimal : covers 26 centers radius := Upper.configuration_covers

end DiskCovering.N26

/-! Unified upper-bound cover entrypoint for 26 disks. -/
