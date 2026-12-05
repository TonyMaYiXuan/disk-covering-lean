module

public import DiskCovering.N6.Root.Actual

namespace DiskCovering.N6

/-- The six centers at the certified stationary root. -/
@[expose] public noncomputable def centers : Fin 6 → Point := actualCenters a b radius

end DiskCovering.N6
