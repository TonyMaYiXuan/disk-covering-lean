module

public import DiskCovering.Basic
import DiskCovering.N27.Root.Existence
import DiskCovering.N27.Upper.CenterFormula

namespace DiskCovering.N27

/-- The 27 centers evaluated at the isolated root used by the optimal radius. -/
public noncomputable def centers : Fin 27 → Point := centersAt Root.exactRoot

end DiskCovering.N27
