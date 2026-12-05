module

public import DiskCovering.N11.Root.RootSubstitutionInput0Data
meta import DiskCovering.N11.Root.RootSubstitutionInput0Data

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace DiskCovering.N11.RootSubstitution11

theorem actualEvaluation0 : actualResidueEvaluation0 := by
  unfold actualResidueEvaluation0
  rw [← evalResidueIntPow2_eq]
  native_decide


end DiskCovering.N11.RootSubstitution11
