module

public import DiskCovering.N19.Lower.Classification.CaseExclusion
public import DiskCovering.N19.Lower.Residual.Actual

@[expose] public section

namespace DiskCovering.N19.Lower.Classification
open Root (radius)
open DiskCovering.Proof (NoStrictCover)

theorem no_strict_cover : NoStrictCover 19 radius :=
  no_strict_cover_of_hexagon Residual.Hexagon.Actual.hexagon

end DiskCovering.N19.Lower.Classification
