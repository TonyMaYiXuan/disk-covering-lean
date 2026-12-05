module

public import DiskCovering.N11.Lower.Classification.CensusGraphRuntime
meta import DiskCovering.N11.Lower.Classification.CensusGraphRuntime
public import DiskCovering.N11.Lower.Classification.CensusSurvivorRuntime
meta import DiskCovering.N11.Lower.Classification.CensusSurvivorRuntime
public import DiskCovering.N11.Lower.Classification.CensusExitGateFarkas101
meta import DiskCovering.N11.Lower.Classification.CensusExitGateFarkas101

@[expose] public section

namespace DiskCovering.N11.ProofTasks
open DiskCovering.N11.Classification
open DiskCovering.N11.Frontier11
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem disposition101Memo11_true :
    classifyRowsMemo actualCensus11.rows101
      (actualCensus11.rows101.map graphAnchorDistanceMatrixMemo)
      actualCensus11.farkas101 actualSurvivors101 = true := by
  native_decide

theorem disposition101Check11_true : disposition101Check = true := by
  apply classifyRowsMemo_sound _ _ _ _ 10 271 farkas101Check11_true
  simpa only [graphAnchorDistanceMatrixMemo_eq] using disposition101Memo11_true
end DiskCovering.N11.ProofTasks
