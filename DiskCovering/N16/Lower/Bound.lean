module

public import DiskCovering.N16.Configuration
public import DiskCovering.Proof.StrictCompetitor
import DiskCovering.N16.Lower.Classification.GlobalLower

/-! Unified lower-bound entrypoint for 16 disks. -/
namespace DiskCovering.N16.Lower
open DiskCovering.Proof (NoStrictCover)

/-- No configuration of sixteen disks can cover the unit disk at a strictly smaller radius. -/
public theorem no_strict_cover : NoStrictCover 16 radius :=
  Classification.no_strict_cover

end DiskCovering.N16.Lower
