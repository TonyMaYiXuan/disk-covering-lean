module

public import DiskCovering.N29.Configuration
import DiskCovering.N29.Upper.Mesh

@[expose] public section

namespace DiskCovering.N29

public theorem covers_optimal : covers 29 centers radius :=
  Upper.Mesh.sameRootCover exactRoot exactRoot_spec.1 exactRoot_spec.2

end DiskCovering.N29
