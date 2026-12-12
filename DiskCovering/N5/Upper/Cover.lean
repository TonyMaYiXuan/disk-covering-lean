module

public import DiskCovering.N5.Configuration
import DiskCovering.N5.Upper.Construction
import DiskCovering.N5.Root.Contacts

namespace DiskCovering.N5
open Root (boundary_contact halfChord_in_branch_box radius_in_branch_box)

/-- The stated centers cover the unit disk at the optimal radius. -/
public theorem covers_optimal : covers 5 centers radius :=
  Upper.covers_points radius_in_branch_box halfChord_in_branch_box boundary_contact

end DiskCovering.N5
