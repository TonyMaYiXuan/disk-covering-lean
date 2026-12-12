module

public import DiskCovering.N20.Lower.Classification.NormalForms.FiniteCoverageCheck
meta import DiskCovering.N20.Lower.Classification.NormalForms.FiniteCoverageCheck

public section

namespace DiskCovering.N20.Lower.Classification.NormalForms.FiniteCoverage

private theorem runBranch2_checked :
    runBranch DiskCovering.N20.Lower.Classification.NetworkIndex.entries Matching.targets 2 = true := by
  native_decide

theorem branch2_checked : branchCheck 2 = true :=
  (runBranch_eq 2).symm.trans runBranch2_checked

end DiskCovering.N20.Lower.Classification.NormalForms.FiniteCoverage
