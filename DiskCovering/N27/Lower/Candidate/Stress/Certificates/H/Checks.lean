module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.CheckPart

@[expose] public section

namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Upper.StressChart.Circuit.ResidualH

theorem checked (i j : Fin 5) : DiskCovering.N27.Lower.Candidate.Stress.Certificates.Upper.StressBlocks.MatrixResidual.test y boxes ((1 / 1000) : ℚ) i j = true := by
  fin_cases i
  · exact checked0 j
  · exact checked1 j
  · exact checked2 j
  · exact checked3 j
  · exact checked4 j

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Upper.StressChart.Circuit.ResidualH
