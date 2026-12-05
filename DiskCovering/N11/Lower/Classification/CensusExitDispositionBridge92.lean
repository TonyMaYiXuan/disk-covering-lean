module

public import DiskCovering.N11.Lower.Classification.CensusTerminal

@[expose] public section

namespace DiskCovering.N11.ProofTasks

open DiskCovering.N11.Classification

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem disposition92_at11
    (hdisp : classifyRows actualCensus11.rows92
      (actualCensus11.rows92.map graphAnchorDistanceMatrix)
      actualCensus11.farkas92 (actualSurvivors92 ++ [actualCandidateState]) = true)
    (i : ℕ) (row : CensusState11)
    (hrow : actualCensus11.rows92[i]? = some row) :
    classifyOne row (graphAnchorDistanceMatrix row) actualCensus11.farkas92
      (actualSurvivors92 ++ [actualCandidateState]) = true := by
  have hkey : (actualCensus11.rows92.map graphAnchorDistanceMatrix)[i]? =
      some (graphAnchorDistanceMatrix row) := by simp [hrow]
  exact classifyRows_true_at11 actualCensus11.rows92
    (actualCensus11.rows92.map graphAnchorDistanceMatrix) actualCensus11.farkas92
    (actualSurvivors92 ++ [actualCandidateState]) hdisp i row
    (graphAnchorDistanceMatrix row) (by simpa using hrow) hkey

end DiskCovering.N11.ProofTasks
