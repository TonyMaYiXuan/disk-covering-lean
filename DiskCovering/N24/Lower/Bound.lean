module

public import DiskCovering.N24.Configuration
import DiskCovering.N24.Lower.Classification.OriginalLayers
public import DiskCovering.Proof.StrictCompetitor

/-! Unified lower-bound entrypoint for 24 disks. -/
namespace DiskCovering.N24.Lower

/-- No strict competitor exists below the canonical radius for 24 disks. -/
public theorem no_strict_cover : DiskCovering.Proof.NoStrictCover 24 radius :=
  Classification.no_strict_cover_24

end DiskCovering.N24.Lower
