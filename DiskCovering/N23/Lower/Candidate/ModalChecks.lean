module

public import DiskCovering.N23.Lower.Candidate.ModalCurvature
meta import DiskCovering.N23.Lower.Candidate.ModalCurvature

@[expose] public section

/-! Closed scalar gates.  The matrix-family gate is intentionally in a
separate module so scalar reconstruction can be compiled and audited first.
These declarations require real Lean execution locally; the cloud session
has only independently checked their rational inputs. -/
namespace DiskCovering.N23.Candidate.ModalChecks
open Modal

theorem format_checked : formatCheck supplied = true := by native_decide
theorem phase_checked : phaseCheck supplied = true := by native_decide
theorem trigonometry_checked : trigonometryCheck supplied = true := by native_decide
theorem table_checked : ModalScalar.tableCheck supplied = true := by native_decide
theorem rounding_checked : ModalScalar.modeRoundingCheck supplied = true := by native_decide
theorem budget_checked : ModalCurvature.roundingBudgetCheck supplied = true := by native_decide

theorem scalar_checks : ModalCurvature.ScalarChecks supplied :=
  ⟨format_checked,phase_checked,trigonometry_checked,table_checked,rounding_checked⟩

end DiskCovering.N23.Candidate.ModalChecks
