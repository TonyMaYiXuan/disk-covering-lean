module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Data
meta import DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Data

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualH

theorem checked0 : ∀ j : Fin 5, DiskCovering.N27.Upper.StressBlocks.MatrixResidual.test y boxes ((1 / 1000) : ℚ) 0 j = true := by
  native_decide

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualH
