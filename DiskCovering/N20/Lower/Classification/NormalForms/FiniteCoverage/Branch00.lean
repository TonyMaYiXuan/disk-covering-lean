module

public import DiskCovering.N20.Lower.Classification.NormalForms.FiniteCoverageCheck
meta import DiskCovering.N20.Lower.Classification.NormalForms.FiniteCoverageCheck

public section

namespace DiskCovering.N20.Lower.Classification.NormalForms.FiniteCoverage

private theorem runBranch0_checked :
    runBranch DiskCovering.N20.Lower.Classification.NetworkIndex.entries Matching.targets 0 = true := by
  native_decide

theorem branch0_checked : branchCheck 0 = true :=
  (runBranch_eq 0).symm.trans runBranch0_checked

end DiskCovering.N20.Lower.Classification.NormalForms.FiniteCoverage
