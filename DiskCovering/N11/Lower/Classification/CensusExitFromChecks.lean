module

public import DiskCovering.N11.Lower.Classification.CensusExitConditional92
public import DiskCovering.N11.Lower.Classification.CensusExitConditional101

@[expose] public section

/-! Recover the census theorem from the checked enumeration and disposition of both families. -/

namespace DiskCovering.N11.ProofTasks

open DiskCovering.N11.Classification
open DiskCovering.N11.Frontier11

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem censusGoal_of_fixed_checks
    (hsearch92 : Frontier11.searchFuel
      (Frontier11.acceptMask 9 2 actualCensus11.rows92 decodedBuckets92)
      11 (Frontier11.initialState 9) = true)
    (hsearch101 : Frontier11.searchFuel
      (Frontier11.acceptMask 10 1 actualCensus11.rows101 decodedBuckets101)
      10 (Frontier11.initialState 10) = true)
    (hdisp92 : classifyRows actualCensus11.rows92
      (actualCensus11.rows92.map graphAnchorDistanceMatrix)
      actualCensus11.farkas92 (actualSurvivors92 ++ [actualCandidateState]) = true)
    (hdisp101 : classifyRows actualCensus11.rows101
      (actualCensus11.rows101.map graphAnchorDistanceMatrix)
      actualCensus11.farkas101 actualSurvivors101 = true) :
    WeakCensus11.CensusGoal := by
  intro ρ input
  rcases input.families with h92 | h101
  · exact censusGoal92_of_fixed_checks input h92
      (by simpa [h92.1] using hsearch92) hdisp92
  · exact censusGoal101_of_fixed_checks input h101
      (by simpa [h101.1] using hsearch101) hdisp101

end DiskCovering.N11.ProofTasks
