module

public import DiskCovering.N20.Lower.Classification.NormalForms.FiniteCoverageCheck
meta import DiskCovering.N20.Lower.Classification.NormalForms.FiniteCoverageCheck

public section

namespace DiskCovering.N20.Lower.Classification.NormalForms.FiniteCoverage

private theorem runBranch4_checked :
    runBranch DiskCovering.N20.Lower.Classification.NetworkIndex.entries Matching.targets 4 = true := by
  native_decide

theorem branch4_checked : branchCheck 4 = true :=
  (runBranch_eq 4).symm.trans runBranch4_checked

end DiskCovering.N20.Lower.Classification.NormalForms.FiniteCoverage
