module

public import DiskCovering.N25.Configuration
import DiskCovering.N25.Lower.Classification.GlobalLower
public import DiskCovering.Proof.StrictCompetitor

/-! Unified lower-bound entrypoint for 25 disks. -/
namespace DiskCovering.N25.Lower

/-- No strict competitor exists below the canonical radius for 25 disks. -/
public theorem no_strict_cover : DiskCovering.Proof.NoStrictCover 25 radius :=
  Classification.GlobalLower.no_strict_cover

end DiskCovering.N25.Lower
