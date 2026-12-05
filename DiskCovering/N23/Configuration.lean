module

public import DiskCovering.Basic
import DiskCovering.N23.Root.Realization

namespace DiskCovering.N23

/-- The isolated four-parameter root's small-disk radius. -/
public noncomputable def radius : ℝ := Internal.radius

/-- The 23 physical centers recovered from that same root. -/
public noncomputable def centers : Fin 23 → Point := Internal.centers

end DiskCovering.N23
