module

public import DiskCovering.N11.Lower.Classification.CensusGraphRuntime
meta import DiskCovering.N11.Lower.Classification.CensusGraphRuntime
public import DiskCovering.N11.Lower.Classification.CensusSurvivorRuntime
meta import DiskCovering.N11.Lower.Classification.CensusSurvivorRuntime
public import DiskCovering.N11.Lower.Classification.CensusExitGateFarkas92
meta import DiskCovering.N11.Lower.Classification.CensusExitGateFarkas92

@[expose] public section

namespace DiskCovering.N11.ProofTasks
open DiskCovering.N11.Classification
open DiskCovering.N11.Frontier11
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem disposition92Memo11_true :
    classifyRowsMemo actualCensus11.rows92
      (actualCensus11.rows92.map graphAnchorDistanceMatrixMemo)
      actualCensus11.farkas92 (actualSurvivors92 ++ [actualCandidateState]) = true := by
  native_decide

theorem disposition92Check11_true : disposition92Check = true := by
  apply classifyRowsMemo_sound _ _ _ _ 9 169 farkas92Check11_true
  simpa only [graphAnchorDistanceMatrixMemo_eq] using disposition92Memo11_true
end DiskCovering.N11.ProofTasks
