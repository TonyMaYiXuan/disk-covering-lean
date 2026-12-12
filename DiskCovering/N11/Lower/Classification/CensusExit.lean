module

public import DiskCovering.N11.Lower.Classification.CensusExitConditional92
public import DiskCovering.N11.Lower.Classification.CensusExitConditional101
public import DiskCovering.N11.Lower.Classification.CensusExitSearchFastBridge
public import DiskCovering.N11.Lower.Classification.CensusExitGateEnumeration92
public import DiskCovering.N11.Lower.Classification.CensusExitGateEnumeration101
public import DiskCovering.N11.Lower.Classification.CensusExitGateDisposition92
public import DiskCovering.N11.Lower.Classification.CensusExitGateDisposition101

@[expose] public section

-- Folded from CensusExitFromChecks.lean
/-! Recover the census theorem from the checked enumeration and disposition of both families. -/

namespace DiskCovering.N11.Lower.Classification.ProofTasks

open DiskCovering.N11.Lower.Classification.CensusData CensusData.Rows92 CensusData.Rows101 CensusData.FarkasRows92 CensusData.FarkasRows101
open DiskCovering.N11.Lower.Classification.Frontier11 Frontier.Frontier11

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem censusGoal_of_fixed_checks
    (hsearch92 : Frontier.Frontier11.searchFuel
      (Frontier.Frontier11.acceptMask 9 2 actualCensus11.rows92 decodedBuckets92)
      11 (Frontier.Frontier11.initialState 9) = true)
    (hsearch101 : Frontier.Frontier11.searchFuel
      (Frontier.Frontier11.acceptMask 10 1 actualCensus11.rows101 decodedBuckets101)
      10 (Frontier.Frontier11.initialState 10) = true)
    (hdisp92 : classifyRows actualCensus11.rows92
      (actualCensus11.rows92.map graphAnchorDistanceMatrix)
      actualCensus11.farkas92 (actualSurvivors92 ++ [actualCandidateState]) = true)
    (hdisp101 : classifyRows actualCensus11.rows101
      (actualCensus11.rows101.map graphAnchorDistanceMatrix)
      actualCensus11.farkas101 actualSurvivors101 = true) :
    DiskCovering.N11.Lower.Classification.WeakCensus11.CensusGoal := by
  intro ρ input
  rcases input.families with h92 | h101
  · exact censusGoal92_of_fixed_checks input h92
      (by simpa [h92.1] using hsearch92) hdisp92
  · exact censusGoal101_of_fixed_checks input h101
      (by simpa [h101.1] using hsearch101) hdisp101

end DiskCovering.N11.Lower.Classification.ProofTasks

/-! Assemble the complete actual census from the original finite checks. -/
namespace DiskCovering.N11.Lower.Classification.ProofTasks

open DiskCovering.N11.Lower.Classification.Frontier11 Frontier.Frontier11
open DiskCovering.N11.Lower.Classification.CensusData CensusData.Rows92 CensusData.Rows101 CensusData.FarkasRows92 CensusData.FarkasRows101

theorem search_of_enumerationCheck
    (B I fuel : Nat) (rows : Array CensusState11) (encoded : Array String)
    (h : enumerationCheck B I fuel rows encoded = true) :
    searchFuel (acceptMask B I rows ((Frontier.Frontier11.BucketCodec.decodeTable encoded).getD #[]))
      fuel (initialState B) = true := by
  unfold enumerationCheck at h
  cases hdecode : Frontier.Frontier11.BucketCodec.decodeTable encoded with
  | none => simp only [hdecode, Bool.false_eq_true] at h
  | some buckets => simpa only [hdecode, Option.getD_some] using h

theorem censusGoal_of_remaining_checks
    (h92 : searchFuelFast acceptMaskFast92 11 (initialState 9) = true)
    (hdisp92 : disposition92Check = true)
    (hdisp101 : disposition101Check = true) : DiskCovering.N11.Lower.Classification.WeakCensus11.CensusGoal := by
  apply censusGoal_of_fixed_checks (search92_original_of_fast h92)
  · exact search_of_enumerationCheck 10 1 10 actualCensus11.rows101 buckets101
      enumeration101Check11_true
  · exact hdisp92
  · exact hdisp101

theorem censusGoal_of_enumeration92
    (h92 : searchFuelFast acceptMaskFast92 11 (initialState 9) = true) :
    DiskCovering.N11.Lower.Classification.WeakCensus11.CensusGoal :=
  censusGoal_of_remaining_checks h92 disposition92Check11_true disposition101Check11_true

theorem censusGoal : DiskCovering.N11.Lower.Classification.WeakCensus11.CensusGoal :=
  censusGoal_of_enumeration92 enumeration92Fast_true

end DiskCovering.N11.Lower.Classification.ProofTasks
