module

public import DiskCovering.N16.Lower.Candidate.QuinticMatrixWordsCheck

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N16.Candidate.QuinticFiniteFacts

open DiskCovering.FiniteMatrixCertificate
open DiskCovering.N16.Candidate.QuinticState
open DiskCovering.N16.Candidate.QuinticMatrixFastBinding

theorem blockCheck_true (b : Fin blockCount) : blockCheck b = true := by
  have h := (allFin_eq_true_iff
    (fun b : Fin blockCount => blockCheck b)).mp allBlockChecks_true b
  exact h

theorem matrix_positive (b : Fin blockCount) :
    (matrixAt b).map ((↑) : ℚ → ℝ) |>.PosDef := by
  exact DiskCovering.RationalLDL.checkState_sound (matrixAt b) (stateAt b)
    (blockCheck_true b)

theorem matrixWords_binding_true :
    matrixWordsBindingCheck = true := matrixWordsBindingCheck_true

end DiskCovering.N16.Candidate.QuinticFiniteFacts
