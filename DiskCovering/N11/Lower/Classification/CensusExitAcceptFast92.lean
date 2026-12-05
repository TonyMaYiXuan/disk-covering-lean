module

public import DiskCovering.N11.Lower.Classification.CensusExitFrontierAcceptFast92
public import DiskCovering.N11.Lower.Classification.CensusExitBridge

@[expose] public section

namespace DiskCovering.N11.ProofTasks

open DiskCovering.N11.Classification
open DiskCovering.N11.Frontier11

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem acceptMaskFast92_sound (selected : Nat)
    (hfast : acceptMaskFast92 selected = true) :
    acceptMask 9 2 actualCensus11.rows92 decodedBuckets92 selected = true := by
  simpa [decodedBuckets92Fast, decodedBuckets92] using
    (acceptMaskFast92_sound_pure selected hfast)

end DiskCovering.N11.ProofTasks
