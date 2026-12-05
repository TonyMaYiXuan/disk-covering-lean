module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Data
public import DiskCovering.N27.Lower.Candidate.Stress.StressRanges
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualB

open scoped Matrix

theorem contains7 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 19) :
    Interval.Contains (boxes 7 j) ((![v753 z, v776 z, v791 z, v817 z, v836 z, v849 z, v868 z, v891 z, v906 z, v919 z, v936 z, v953 z, v970 z, v987 z, v1000 z, v1021 z, v1040 z, v1055 z, v1065 z] : Fin 19 → ℝ) j) := by
  fin_cases j
  · exact range753 z hz
  · exact range776 z hz
  · exact range791 z hz
  · exact range817 z hz
  · exact range836 z hz
  · exact range849 z hz
  · exact range868 z hz
  · exact range891 z hz
  · exact range906 z hz
  · exact range919 z hz
  · exact range936 z hz
  · exact range953 z hz
  · exact range970 z hz
  · exact range987 z hz
  · exact range1000 z hz
  · exact range1021 z hz
  · exact range1040 z hz
  · exact range1055 z hz
  · exact range1065 z hz

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualB
