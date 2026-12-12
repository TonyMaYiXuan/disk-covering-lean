module

public import DiskCovering.N17.Lower.Classification.GlobalLower

namespace DiskCovering.N17.Lower

/-- No strict competitor exists below the canonical radius for 17 disks. -/
public theorem no_strict_cover : DiskCovering.Proof.NoStrictCover 17 radius :=
  Classification.no_strict_cover

end DiskCovering.N17.Lower
