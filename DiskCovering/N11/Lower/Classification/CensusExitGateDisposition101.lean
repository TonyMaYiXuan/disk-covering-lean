module

public import DiskCovering.N11.Lower.Classification.CensusCertificate
meta import DiskCovering.N11.Lower.Classification.CensusCertificate
public import DiskCovering.N11.Lower.Classification.CensusGraphRuntime
public import DiskCovering.N11.Lower.Classification.CensusSurvivorRuntime
meta import DiskCovering.N11.Lower.Classification.CensusGraphRuntime
meta import DiskCovering.N11.Lower.Classification.CensusSurvivorRuntime

@[expose] public section

-- Folded from CensusExitGateFarkas101.lean
namespace DiskCovering.N11.Lower.Classification.ProofTasks

open DiskCovering.N11.Lower.Classification.CensusData CensusData.Rows92 CensusData.Rows101 CensusData.FarkasRows92 CensusData.FarkasRows101

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem farkas101Check11_true :
    checkFarkasTable actualCensus11.farkas101 10 271 = true := by
  native_decide

end DiskCovering.N11.Lower.Classification.ProofTasks

namespace DiskCovering.N11.Lower.Classification.ProofTasks
open DiskCovering.N11.Lower.Classification.CensusData CensusData.Rows92 CensusData.Rows101 CensusData.FarkasRows92 CensusData.FarkasRows101
open Frontier.Frontier11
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
end DiskCovering.N11.Lower.Classification.ProofTasks
