module

public import DiskCovering.N16.Root.Frame

@[expose] public section

namespace DiskCovering.N16
noncomputable section

public abbrev radius : ℝ := Root.radius

/-- The actual sixteen centers in the unit-disk normalization. -/
def centers : Fin 16 → Point :=
  fun i => Geometry.Basic.vsmul radius (Root.rawCenters Root.exactRoot i)

end
end DiskCovering.N16
