module

public import DiskCovering.N29.Lower.Classification.TenInnerReplay
meta import DiskCovering.N29.Lower.Classification.TenInnerReplay

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.TenInnerRadial
open DiskCovering.N29.Lower.Classification.TenPrice

theorem eighteen_outer_run : fixedRun .eighteen (outerCap .eighteen) outerDomain 24 = true := by native_decide
theorem eighteen_far_run : fixedRun .eighteen (shellCap .eighteen) farDomain 24 = true := by native_decide
theorem eighteen_near_run : nearRun .eighteen nearDomain distanceDomain 32 = true := by native_decide

theorem eighteen_caps : FiniteCaps .eighteen :=
  caps_of_replay eighteen_outer_run eighteen_far_run eighteen_near_run

end DiskCovering.N29.Lower.Classification.TenInnerRadial
