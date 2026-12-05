module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Data
meta import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Data

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualB

theorem checked16 : ∀ j : Fin 19, DiskCovering.N27.Upper.StressBlocks.MatrixResidual.test y boxes ((1 / 1000000000000000000000000000000) : ℚ) 16 j = true := by
  native_decide

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualB
