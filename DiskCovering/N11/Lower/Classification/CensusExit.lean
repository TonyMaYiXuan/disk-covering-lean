module

public import DiskCovering.N11.Lower.Classification.CensusExitFromChecks
public import DiskCovering.N11.Lower.Classification.CensusExitSearchFastBridge
public import DiskCovering.N11.Lower.Classification.CensusExitGateEnumeration92
public import DiskCovering.N11.Lower.Classification.CensusExitGateEnumeration101
public import DiskCovering.N11.Lower.Classification.CensusExitGateDisposition92
public import DiskCovering.N11.Lower.Classification.CensusExitGateDisposition101

@[expose] public section

/-! Assemble the complete actual census from the original finite checks. -/
namespace DiskCovering.N11.ProofTasks

open DiskCovering.N11.Frontier11
open DiskCovering.N11.Classification

theorem search_of_enumerationCheck
    (B I fuel : Nat) (rows : Array CensusState11) (encoded : Array String)
    (h : enumerationCheck B I fuel rows encoded = true) :
    searchFuel (acceptMask B I rows ((BucketCodec.decodeTable encoded).getD #[]))
      fuel (initialState B) = true := by
  unfold enumerationCheck at h
  cases hdecode : BucketCodec.decodeTable encoded with
  | none => simp only [hdecode, Bool.false_eq_true] at h
  | some buckets => simpa only [hdecode, Option.getD_some] using h

theorem censusGoal_of_remaining_checks
    (h92 : searchFuelFast acceptMaskFast92 11 (initialState 9) = true)
    (hdisp92 : disposition92Check = true)
    (hdisp101 : disposition101Check = true) : WeakCensus11.CensusGoal := by
  apply censusGoal_of_fixed_checks (search92_original_of_fast h92)
  · exact search_of_enumerationCheck 10 1 10 actualCensus11.rows101 buckets101
      enumeration101Check11_true
  · exact hdisp92
  · exact hdisp101

theorem censusGoal_of_enumeration92
    (h92 : searchFuelFast acceptMaskFast92 11 (initialState 9) = true) :
    WeakCensus11.CensusGoal :=
  censusGoal_of_remaining_checks h92 disposition92Check11_true disposition101Check11_true

theorem censusGoal : WeakCensus11.CensusGoal :=
  censusGoal_of_enumeration92 enumeration92Fast_true

end DiskCovering.N11.ProofTasks
