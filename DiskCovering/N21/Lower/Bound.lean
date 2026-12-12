module

public import DiskCovering.N21.Lower.Classification.GlobalLower

namespace DiskCovering.N21.Lower

/-- No strict competitor exists below the canonical radius for 21 disks. -/
public theorem no_strict_cover : DiskCovering.Proof.NoStrictCover 21 radius :=
  Classification.no_strict_cover

end DiskCovering.N21.Lower
