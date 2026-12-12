module

public import DiskCovering.N28.Lower.B16.LowDegree.All
public import DiskCovering.N28.Lower.B16.CaseCover

@[expose] public section

namespace DiskCovering.N28.Lower.B16

theorem bounds : DiskCovering.N28.Lower.Classification.CaseCover.SixteenOwners :=
  bounds_of_low LowDegree.actual_excludes

end DiskCovering.N28.Lower.B16
