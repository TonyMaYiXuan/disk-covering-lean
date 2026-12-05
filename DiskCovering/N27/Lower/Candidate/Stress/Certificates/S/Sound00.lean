module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data
public import DiskCovering.N27.Lower.Candidate.Stress.StressRanges
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualS

open scoped Matrix

theorem contains0 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 16) :
    Interval.Contains (boxes 0 j) ((![v1073 z, v1075 z, v1077 z, v1073 z, v1073 z, v1073 z, v1079 z, v1077 z, v1073 z, v1073 z, v1073 z, v1073 z, v1073 z, v1073 z, v1073 z, v1073 z] : Fin 16 → ℝ) j) := by
  fin_cases j
  · exact range1073 z hz
  · exact range1075 z hz
  · exact range1077 z hz
  · exact range1073 z hz
  · exact range1073 z hz
  · exact range1073 z hz
  · exact range1079 z hz
  · exact range1077 z hz
  · exact range1073 z hz
  · exact range1073 z hz
  · exact range1073 z hz
  · exact range1073 z hz
  · exact range1073 z hz
  · exact range1073 z hz
  · exact range1073 z hz
  · exact range1073 z hz

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualS
