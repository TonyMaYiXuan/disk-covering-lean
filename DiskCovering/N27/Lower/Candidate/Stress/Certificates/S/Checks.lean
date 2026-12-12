module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.CheckPart

@[expose] public section

namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Upper.StressChart.Circuit.ResidualS

theorem checked (i j : Fin 16) : DiskCovering.N27.Lower.Candidate.Stress.Certificates.Upper.StressBlocks.MatrixResidual.test y boxes ((1 / 1000) : ℚ) i j = true := by
  fin_cases i
  · exact checked0 j
  · exact checked1 j
  · exact checked2 j
  · exact checked3 j
  · exact checked4 j
  · exact checked5 j
  · exact checked6 j
  · exact checked7 j
  · exact checked8 j
  · exact checked9 j
  · exact checked10 j
  · exact checked11 j
  · exact checked12 j
  · exact checked13 j
  · exact checked14 j
  · exact checked15 j

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Upper.StressChart.Circuit.ResidualS
