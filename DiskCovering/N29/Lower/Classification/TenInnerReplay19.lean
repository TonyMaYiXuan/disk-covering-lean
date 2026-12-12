module

public import DiskCovering.N29.Lower.Classification.TenInnerReplay
meta import DiskCovering.N29.Lower.Classification.TenInnerReplay

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.TenInnerRadial
open DiskCovering.N29.Lower.Classification.TenPrice

theorem nineteen_outer_run : fixedRun .nineteen (outerCap .nineteen) outerDomain 24 = true := by native_decide
theorem nineteen_far_run : fixedRun .nineteen (shellCap .nineteen) farDomain 24 = true := by native_decide
theorem nineteen_near_run : nearRun .nineteen nearDomain distanceDomain 32 = true := by native_decide

theorem nineteen_caps : FiniteCaps .nineteen :=
  caps_of_replay nineteen_outer_run nineteen_far_run nineteen_near_run

end DiskCovering.N29.Lower.Classification.TenInnerRadial
