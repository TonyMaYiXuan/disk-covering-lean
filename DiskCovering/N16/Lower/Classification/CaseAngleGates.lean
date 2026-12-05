module

public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N16.Lower.Classification.CaseAngleGates.Block000
public import DiskCovering.N16.Lower.Classification.CaseAngleGates.Block001
public import DiskCovering.N16.Lower.Classification.CaseAngleGates.Block002
public import DiskCovering.N16.Lower.Classification.CaseAngleGates.Block003
public import DiskCovering.N16.Lower.Classification.CaseAngleGates.Block004
public import DiskCovering.N16.Lower.Classification.CaseAngleGates.Block005

@[expose] public section

/-! Bounded Lean gates for the 34 actual original angular matrices. -/

namespace DiskCovering.N16.Classification

open DiskCovering.N16.Residual.Forest

open DiskCovering.N16.Classification

private def caseAngleBlocks : List {rows : List (Fin 176) // rows.all caseAngleCheck = true} :=
  [⟨actual34.take 6, CaseAngleGates.Block000.checked⟩,
   ⟨(actual34.drop 6).take 6, CaseAngleGates.Block001.checked⟩,
   ⟨(actual34.drop 12).take 6, CaseAngleGates.Block002.checked⟩,
   ⟨(actual34.drop 18).take 6, CaseAngleGates.Block003.checked⟩,
   ⟨(actual34.drop 24).take 6, CaseAngleGates.Block004.checked⟩,
   ⟨(actual34.drop 30).take 3, CaseAngleGates.Block005.checked⟩,
   ⟨[Classification.Input.candidateCase], by simpa using candidate_caseAngle_checked⟩]

private def checkedAngles :=
  IndexedBlocks.flattenCheckedLists caseAngleCheck caseAngleBlocks

private theorem actual34_eq_checked_rows : actual34 = checkedAngles.val := by
  decide +kernel

theorem caseAngle_all_actual34 : actual34.all caseAngleCheck = true :=
  actual34_eq_checked_rows.symm ▸ checkedAngles.property

theorem caseAngle_of_actual34 (k : Fin 176) (hk : k ∈ actual34) : caseAngleCheck k = true :=
  (List.all_eq_true.mp caseAngle_all_actual34) k hk

end DiskCovering.N16.Classification
