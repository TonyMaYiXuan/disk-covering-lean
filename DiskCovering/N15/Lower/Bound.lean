module

public import DiskCovering.N15.Configuration
public import DiskCovering.Proof.StrictCompetitor
import DiskCovering.N15.Lower.Classification.ActualExclusion

/-! Unified lower-bound entrypoint for 15 disks. -/
namespace DiskCovering.N15.Lower
open DiskCovering.Proof (NoStrictCover)

/-- No configuration of fifteen disks can cover the unit disk at a strictly smaller radius. -/
public theorem no_strict_cover : NoStrictCover 15 radius :=
  Classification.actual_no_strict_cover

end DiskCovering.N15.Lower
