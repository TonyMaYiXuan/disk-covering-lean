module

public import DiskCovering.N20.Lower.Classification.NormalForms.FiniteCoverageCheck
meta import DiskCovering.N20.Lower.Classification.NormalForms.FiniteCoverageCheck

public section

namespace DiskCovering.N20.Lower.Classification.NormalForms.FiniteCoverage

private theorem runBranch3_checked :
    runBranch DiskCovering.N20.Lower.Classification.NetworkIndex.entries Matching.targets 3 = true := by
  native_decide

theorem branch3_checked : branchCheck 3 = true :=
  (runBranch_eq 3).symm.trans runBranch3_checked

end DiskCovering.N20.Lower.Classification.NormalForms.FiniteCoverage
