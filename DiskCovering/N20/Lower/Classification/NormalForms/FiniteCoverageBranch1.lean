module

public import DiskCovering.N20.Lower.Classification.NormalForms.FiniteCoverageCheck
meta import DiskCovering.N20.Lower.Classification.NormalForms.FiniteCoverageCheck

public section

namespace DiskCovering.N20.Classification.NormalForms

private theorem runBranch1_checked :
    runBranch NetworkIndex.entries Matching.targets 1 = true := by
  native_decide

theorem branch1_checked : branchCheck 1 = true :=
  (runBranch_eq 1).symm.trans runBranch1_checked

end DiskCovering.N20.Classification.NormalForms
