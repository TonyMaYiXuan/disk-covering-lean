module

public import DiskCovering.N18.Lower.Classification.GlobalLower

namespace DiskCovering.N18.Lower
open Root (radius)

/-- No strict competitor exists below the canonical radius for 18 disks. -/
public theorem no_strict_cover : DiskCovering.Proof.NoStrictCover 18 radius :=
  Classification.no_strict_cover

end DiskCovering.N18.Lower
