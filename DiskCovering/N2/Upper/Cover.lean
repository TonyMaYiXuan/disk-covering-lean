module

public import DiskCovering.N2.Configuration
import Mathlib.Tactic.NormNum

namespace DiskCovering.N2

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 2 centers radius := by
  refine ⟨by norm_num [radius], fun p hp => ⟨0, ?_⟩⟩
  simpa [radius, centers, inUnitDisk] using hp

end DiskCovering.N2
