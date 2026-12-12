module

public import DiskCovering.N19.Lower.Classification.GlobalLower

namespace DiskCovering.N19.Lower

/-- No strict competitor exists below the canonical radius for 19 disks. -/
public theorem no_strict_cover : DiskCovering.Proof.NoStrictCover 19 DiskCovering.N19.Root.radius :=
  Classification.no_strict_cover

end DiskCovering.N19.Lower
