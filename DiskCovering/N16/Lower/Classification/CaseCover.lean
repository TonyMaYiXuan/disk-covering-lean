module

public import DiskCovering.N16.Lower.Classification.FanExtraction
public import DiskCovering.N16.Lower.Classification.GeometryExit
public import DiskCovering.N16.Lower.Classification.SmallCycleExit

@[expose] public section

namespace DiskCovering.N16.Lower.Classification
open Root (radius)
open DiskCovering.Proof (StrictCaseCover)

open DiskCovering.N16.Root


theorem actual_case_cover : StrictCaseCover 16 radius FanCaseRealization :=
  case_cover_of_fan_source geometryGoal smallCycleGoal fanSource

end DiskCovering.N16.Lower.Classification
