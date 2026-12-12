module

public import DiskCovering.N25.Root.ExactRoot
public import DiskCovering.N25.Upper.Data

@[expose] public section

/-! The exact 25 centers normalized by the one public radius.  The rational-pair
source table is shared with the finite checks, so there is no independent
real-valued coordinate copy. -/

namespace DiskCovering.N25
open Geometry.Basic (vsmul)
open Upper.QuadraticMeshCertificate
noncomputable section

public abbrev radius : ℝ := Root.radius

def centers : Fin 25 → Point :=
  fun i => vsmul radius (denote (Upper.UpperData.centerData i))

end
end DiskCovering.N25
