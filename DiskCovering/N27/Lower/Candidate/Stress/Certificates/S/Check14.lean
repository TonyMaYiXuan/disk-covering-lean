module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data
meta import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualS

theorem checked14 : ∀ j : Fin 16, DiskCovering.N27.Upper.StressBlocks.MatrixResidual.test y boxes ((1 / 1000) : ℚ) 14 j = true := by
  native_decide

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualS
