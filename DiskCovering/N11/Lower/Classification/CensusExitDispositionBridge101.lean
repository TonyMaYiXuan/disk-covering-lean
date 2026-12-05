module

public import DiskCovering.N11.Lower.Classification.CensusTerminal

@[expose] public section

namespace DiskCovering.N11.ProofTasks

open DiskCovering.N11.Classification

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem disposition101_at11
    (hdisp : classifyRows actualCensus11.rows101
      (actualCensus11.rows101.map graphAnchorDistanceMatrix)
      actualCensus11.farkas101 actualSurvivors101 = true)
    (i : ℕ) (row : CensusState11)
    (hrow : actualCensus11.rows101[i]? = some row) :
    classifyOne row (graphAnchorDistanceMatrix row) actualCensus11.farkas101
      actualSurvivors101 = true := by
  have hkey : (actualCensus11.rows101.map graphAnchorDistanceMatrix)[i]? =
      some (graphAnchorDistanceMatrix row) := by simp [hrow]
  exact classifyRows_true_at11 actualCensus11.rows101
    (actualCensus11.rows101.map graphAnchorDistanceMatrix) actualCensus11.farkas101
    actualSurvivors101 hdisp i row (graphAnchorDistanceMatrix row)
    (by simpa using hrow) hkey

end DiskCovering.N11.ProofTasks
