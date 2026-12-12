module

public import DiskCovering.N11.Root.SubstitutionInputData.Part00
meta import DiskCovering.N11.Root.SubstitutionInputData.Part00

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace DiskCovering.N11.Root.SubstitutionEvalData.Part00

open DiskCovering.N11.Root.RootSubstitution11 DiskCovering.N11.Root.SubstitutionInputData.Part00

theorem actualEvaluation0 : actualResidueEvaluation0 := by
  unfold actualResidueEvaluation0
  rw [← evalResidueIntPow2_eq]
  native_decide


end DiskCovering.N11.Root.SubstitutionEvalData.Part00
