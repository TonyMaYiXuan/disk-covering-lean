module

public import DiskCovering.N11.Root.Frame

@[expose] public section

namespace DiskCovering.N11
noncomputable section

public abbrev radius : ℝ := Root.radius

/-- The eleven small-disk centers in the unit-disk normalization. -/
def centers : Fin 11 → Point := fun i => Root.vertices (9 + i.val)

end
end DiskCovering.N11
