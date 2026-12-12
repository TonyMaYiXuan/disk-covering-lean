module

public import DiskCovering.N12.Root.ConfigurationData
public import DiskCovering.N12.Root.KKTExistence
public import DiskCovering.N12.Root.Radius

@[expose] public section

namespace DiskCovering.N12
open Root (centersAt kktRoot)

public noncomputable abbrev radius : ℝ := Root.radius

/-- The original labelled centers at the certified KKT root. -/
noncomputable def centers : Fin 12 → Point := centersAt kktRoot

end DiskCovering.N12
