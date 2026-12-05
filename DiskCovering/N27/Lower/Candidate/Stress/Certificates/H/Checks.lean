module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Check00
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Check01
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Check02
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Check03
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Check04

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualH

theorem checked (i j : Fin 5) : DiskCovering.N27.Upper.StressBlocks.MatrixResidual.test y boxes ((1 / 1000) : ℚ) i j = true := by
  fin_cases i
  · exact checked0 j
  · exact checked1 j
  · exact checked2 j
  · exact checked3 j
  · exact checked4 j

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualH
