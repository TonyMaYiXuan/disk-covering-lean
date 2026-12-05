module

public import DiskCovering.N23.Lower.Candidate.ModalMatrices
meta import DiskCovering.N23.Lower.Candidate.ModalMatrices

@[expose] public section

/-! Local exact gate: fixed prefix (2,4), 1001 degree-six
coefficients. No serialized matrix or external executable result. -/
namespace DiskCovering.N23.Candidate.MatrixChecks
set_option maxRecDepth 100000

theorem prefix_02_04 : ModalMatrices.prefixCheck Modal.supplied 2 4 = true := by
  native_decide

end DiskCovering.N23.Candidate.MatrixChecks
