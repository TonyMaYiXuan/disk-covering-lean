module

public import DiskCovering.N11.Lower.Classification.CensusExitBitRuntime
meta import DiskCovering.N11.Lower.Classification.CensusExitBitRuntime
public import DiskCovering.N11.Lower.Classification.CensusExitFrontierAcceptFast92
meta import DiskCovering.N11.Lower.Classification.CensusExitFrontierAcceptFast92

@[expose] public section

namespace DiskCovering.N11.Lower.Classification.CensusExitGate92.ProofTasks
open DiskCovering.N11.Lower.Classification.ProofTasks

open DiskCovering.N11.Lower.Classification.CensusData CensusData.Rows92 CensusData.Rows101 CensusData.FarkasRows92 CensusData.FarkasRows101
open DiskCovering.N11.Lower.Classification.Frontier11 Frontier.Frontier11

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem enumeration92Branch00_11 :
    searchFuelFast acceptMaskFast92 10
      (advance (initialState 9) 0) = true := by
  native_decide

end DiskCovering.N11.Lower.Classification.CensusExitGate92.ProofTasks
