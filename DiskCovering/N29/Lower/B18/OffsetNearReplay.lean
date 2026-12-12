module

public import DiskCovering.N29.Lower.B18.OffsetRun
meta import DiskCovering.N29.Lower.B18.OffsetRun

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset
open Geometry.Circle.HarmonicCapTree

theorem lower_radial_checked : annularRun (leftHalf radialDomain) distanceDomain 47=true := by
  native_decide

end DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset
