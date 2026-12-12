module

public import DiskCovering.N1.Configuration
import Mathlib.Tactic.NormNum

namespace DiskCovering.N1

/-- The stated center covers the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 1 centers radius := by
  refine ⟨by norm_num [radius], fun p hp => ⟨0, ?_⟩⟩
  simpa [radius, centers, inUnitDisk] using hp

end DiskCovering.N1
