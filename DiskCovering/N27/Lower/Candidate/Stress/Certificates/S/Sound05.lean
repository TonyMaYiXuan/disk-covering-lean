module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data
public import DiskCovering.N27.Lower.Candidate.Stress.StressRanges
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualS

open scoped Matrix

theorem contains5 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 16) :
    Interval.Contains (boxes 5 j) ((![v1119 z, v1119 z, v1119 z, v1119 z, v1119 z, v1121 z, v1119 z, v1119 z, v1119 z, v1119 z, v1123 z, v1119 z, v1119 z, v1119 z, v1119 z, v1119 z] : Fin 16 → ℝ) j) := by
  fin_cases j
  · exact range1119 z hz
  · exact range1119 z hz
  · exact range1119 z hz
  · exact range1119 z hz
  · exact range1119 z hz
  · exact range1121 z hz
  · exact range1119 z hz
  · exact range1119 z hz
  · exact range1119 z hz
  · exact range1119 z hz
  · exact range1123 z hz
  · exact range1119 z hz
  · exact range1119 z hz
  · exact range1119 z hz
  · exact range1119 z hz
  · exact range1119 z hz

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualS
