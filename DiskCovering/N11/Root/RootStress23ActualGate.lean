module

public import DiskCovering.N11.Root.RootStress23Checks
meta import DiskCovering.N11.Root.RootStress23Checks

@[expose] public section

/-!
The complete finite acceptance gate for the fixed 23-dimensional stress
certificate.  This evaluates the original nineteen conditions without
changing their indices, data, or rational predicates.
-/
namespace DiskCovering.N11.RootStress23Actual11

theorem actualCheck_eq_true :
    checkStress23 actualCheckIndices = true := by
  native_decide


end DiskCovering.N11.RootStress23Actual11
