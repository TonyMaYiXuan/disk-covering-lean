module

public import DiskCovering.N26.Root.Frame

@[expose] public section

namespace DiskCovering.N26

noncomputable section

abbrev radius : ℝ := Root.radius

/-- The 26 centers of the optimal covering. -/
abbrev centers : Fin 26 → Point := Root.configuration

end

end DiskCovering.N26
