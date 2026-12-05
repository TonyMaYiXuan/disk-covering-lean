module

public import DiskCovering.N23.Lower.Candidate.ModalMatrices
meta import DiskCovering.N23.Lower.Candidate.ModalMatrices

@[expose] public section

/-! Local exact gate: fixed prefix (10,13), 5 degree-six
coefficients. No serialized matrix or external executable result. -/
namespace DiskCovering.N23.Candidate.MatrixChecks
set_option maxRecDepth 100000

theorem prefix_10_13 : ModalMatrices.prefixCheck Modal.supplied 10 13 = true := by
  native_decide

end DiskCovering.N23.Candidate.MatrixChecks
