module

public import DiskCovering.N14.Root.Frame

@[expose] public section

namespace DiskCovering.N14
noncomputable section

public abbrev radius : ℝ := Root.radius

/-- The fourteen small-disk centers in the unit-disk normalization. -/
def centers : Fin 14 → Point := fun i => Root.node ⟨10 + i.val, by omega⟩

end
end DiskCovering.N14
