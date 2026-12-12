module

public import DiskCovering.N11.Root.SubstitutionInputData.Part01
meta import DiskCovering.N11.Root.SubstitutionInputData.Part01

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace DiskCovering.N11.Root.SubstitutionEvalData.Part01

open DiskCovering.N11.Root.RootSubstitution11 DiskCovering.N11.Root.SubstitutionInputData.Part01

theorem actualEvaluation1 : actualResidueEvaluation1 := by
  unfold actualResidueEvaluation1
  rw [← evalResidueIntPow2_eq]
  native_decide


end DiskCovering.N11.Root.SubstitutionEvalData.Part01
