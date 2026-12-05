module

public import DiskCovering.N15.Lower.Census.ActualData
public import DiskCovering.N15.Lower.Census.FarkasData
public import DiskCovering.N15.Lower.Forest.Replay
meta import DiskCovering.N15.Lower.Census.ActualData
meta import DiskCovering.N15.Lower.Census.FarkasData
meta import DiskCovering.N15.Lower.Forest.Replay

@[expose] public section

namespace DiskCovering.N15.Census

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actualCheck : Bool :=
  (parseCensus actualCensusPayload).isSome &&
    actualCensus.check actualFarkas.toArray Forest.actualCases

/-- This computes the complete 2127-row dispatch, the actual 35 multiplier
vectors, every literal transport and all 157 actual difference matrices.
-/
theorem actual_check : actualCheck = true := by native_decide

theorem actual_certificate_checked :
    actualCensus.check actualFarkas.toArray Forest.actualCases = true :=
  (Bool.and_eq_true_iff.mp actual_check).2

theorem actual_dispatch (B : Nat) (p : Parameters) (hp : ParametersValid B p) :
    ∃ row ∈ actualCensus.rows10 ++ actualCensus.rows11, ∃ target,
      targetModel? Forest.actualCases actualCensus row.route = some target ∧
        row.transport.Valid (model B p) target ∧ angleTransportCheck B row.transport = true :=
  CensusCertificate.complete actual_certificate_checked B p hp

private theorem actual_case_mem (i : Fin 157) :
    Forest.actualCase i ∈ Forest.actualCases.toList := by
  have hi : i.val < Forest.actualCases.size := by
    rw [Forest.actual_shape.1]
    exact i.isLt
  have heq : Forest.actualCase i = Forest.actualCases[i.val] := by
    simp [Forest.actualCase, Array.getD, hi]
  rw [heq]
  exact Array.getElem_mem_toList hi

/-- The tree's difference matrix is not an additional black-box premise.
It is the checked closure of the stated original inequalities. -/
theorem actual_difference_constraints (i : Fin 157) :
    ∃ masks, signature (Forest.actualCase i).model = some masks ∧
      ∀ u : Nat → ℝ,
        (∀ j, j < (Forest.actualCase i).model.B → 0 ≤ u j ∧ u j ≤ 1) →
        (∀ row ∈ baseConstraints (Forest.actualCase i).model.B masks, RowHolds row u) →
        (Forest.actualCase i).matrix.Holds u := by
  have hall : Forest.actualCases.toList.all forestMatrixCheck = true := by
    have h := actual_certificate_checked
    simp only [CensusCertificate.check, Bool.and_eq_true_iff] at h
    tauto
  have h := (List.all_eq_true.mp hall) (Forest.actualCase i) (actual_case_mem i)
  cases hs : signature (Forest.actualCase i).model with
  | none => simp [forestMatrixCheck, hs] at h
  | some masks =>
    refine ⟨masks, rfl, ?_⟩
    intro u hu hrows
    apply matrixBinding_sound (by
      simpa [forestMatrixCheck,hs] using (Bool.and_eq_true_iff.mp h).2) u hu hrows

theorem actual_farkas_case_excludes (c : FarkasCase)
    (hc : c ∈ actualCensus.farkasCases.toList) :
    ∃ d, actualFarkas.toArray[c.certificateIndex]? = some d ∧ c.model.B = d.B ∧
      signature c.model = some d.masks ∧
        ∀ x : Fin d.B → ℝ, ¬ GapConstraints d.B d.masks x := by
  have hall : actualCensus.farkasCases.toList.all (FarkasCase.check actualFarkas.toArray) = true := by
    have h := actual_certificate_checked
    simp only [CensusCertificate.check, Bool.and_eq_true_iff] at h
    tauto
  exact FarkasCase.checked_excludes ((List.all_eq_true.mp hall) c hc)

end DiskCovering.N15.Census
