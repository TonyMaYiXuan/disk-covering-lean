module

public import DiskCovering.N19.Lower.Classification.CaseExclusion
public import DiskCovering.N19.Lower.Hexagon.Actual

@[expose] public section

namespace DiskCovering.N19.Classification

theorem no_strict_cover : NoStrictCover 19 radius :=
  no_strict_cover_of_hexagon Hexagon.Actual.hexagon

end DiskCovering.N19.Classification
