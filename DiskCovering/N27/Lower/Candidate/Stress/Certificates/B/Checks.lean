module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Check00
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Check01
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Check02
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Check03
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Check04
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Check05
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Check06
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Check07
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Check08
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Check09
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Check10
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Check11
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Check12
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Check13
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Check14
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Check15
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Check16
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Check17
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Check18

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualB

theorem checked (i j : Fin 19) : DiskCovering.N27.Upper.StressBlocks.MatrixResidual.test y boxes ((1 / 1000000000000000000000000000000) : ℚ) i j = true := by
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
  · exact checked16 j
  · exact checked17 j
  · exact checked18 j

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualB
