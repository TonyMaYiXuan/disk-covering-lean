module

public import DiskCovering.N11.Root.SubstitutionInputData.Part02
meta import DiskCovering.N11.Root.SubstitutionInputData.Part02

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace DiskCovering.N11.Root.SubstitutionEvalData.Part02

open DiskCovering.N11.Root.RootSubstitution11 DiskCovering.N11.Root.SubstitutionInputData.Part02

theorem actualEvaluation2 : actualResidueEvaluation2 := by
  unfold actualResidueEvaluation2
  rw [← evalResidueIntPow2_eq]
  native_decide


end DiskCovering.N11.Root.SubstitutionEvalData.Part02
