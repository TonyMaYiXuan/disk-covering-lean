module

public import DiskCovering.N23.Root.Realization

@[expose] public section

namespace DiskCovering.N23

/-- The isolated four-parameter root's small-disk radius. -/
noncomputable abbrev radius : ℝ := Root.Internal.radius

/-- The 23 physical centers recovered from that same root. -/
noncomputable def centers : Fin 23 → Point := Root.Internal.centers

end DiskCovering.N23
