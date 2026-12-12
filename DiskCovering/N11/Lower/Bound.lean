module

public import DiskCovering.N11.Configuration
public import DiskCovering.Proof.StrictCompetitor
import DiskCovering.N11.Lower.Classification.GlobalLower

/-! Unified lower-bound entrypoint for 11 disks. -/
namespace DiskCovering.N11.Lower
open DiskCovering.Proof (NoStrictCover)

/-- No configuration of eleven disks can cover the unit disk at a strictly smaller radius. -/
public theorem no_strict_cover : NoStrictCover 11 radius :=
  Classification.no_strict_cover

end DiskCovering.N11.Lower
