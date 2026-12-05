module

public import DiskCovering.N11.Root.RootSubstitutionInput1Data
meta import DiskCovering.N11.Root.RootSubstitutionInput1Data

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace DiskCovering.N11.RootSubstitution11

theorem actualEvaluation1 : actualResidueEvaluation1 := by
  unfold actualResidueEvaluation1
  rw [← evalResidueIntPow2_eq]
  native_decide


end DiskCovering.N11.RootSubstitution11
