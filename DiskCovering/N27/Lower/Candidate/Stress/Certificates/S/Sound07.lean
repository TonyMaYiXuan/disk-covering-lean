module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data
public import DiskCovering.N27.Lower.Candidate.Stress.StressRanges
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualS

open scoped Matrix

theorem contains7 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 16) :
    Interval.Contains (boxes 7 j) ((![v1133 z, v1133 z, v1133 z, v1133 z, v1137 z, v1133 z, v1133 z, v1133 z, v1133 z, v1133 z, v1133 z, v1139 z, v1133 z, v1133 z, v1133 z, v1133 z] : Fin 16 → ℝ) j) := by
  fin_cases j
  · exact range1133 z hz
  · exact range1133 z hz
  · exact range1133 z hz
  · exact range1133 z hz
  · exact range1137 z hz
  · exact range1133 z hz
  · exact range1133 z hz
  · exact range1133 z hz
  · exact range1133 z hz
  · exact range1133 z hz
  · exact range1133 z hz
  · exact range1139 z hz
  · exact range1133 z hz
  · exact range1133 z hz
  · exact range1133 z hz
  · exact range1133 z hz

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualS
