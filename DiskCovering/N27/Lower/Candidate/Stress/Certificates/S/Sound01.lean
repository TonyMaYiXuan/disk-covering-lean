module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data
public import DiskCovering.N27.Lower.Candidate.Stress.StressRanges
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualS

open scoped Matrix

theorem contains1 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 16) :
    Interval.Contains (boxes 1 j) ((![v1083 z, v1083 z, v1083 z, v1083 z, v1083 z, v1085 z, v1083 z, v1083 z, v1087 z, v1083 z, v1083 z, v1083 z, v1083 z, v1083 z, v1083 z, v1083 z] : Fin 16 → ℝ) j) := by
  fin_cases j
  · exact range1083 z hz
  · exact range1083 z hz
  · exact range1083 z hz
  · exact range1083 z hz
  · exact range1083 z hz
  · exact range1085 z hz
  · exact range1083 z hz
  · exact range1083 z hz
  · exact range1087 z hz
  · exact range1083 z hz
  · exact range1083 z hz
  · exact range1083 z hz
  · exact range1083 z hz
  · exact range1083 z hz
  · exact range1083 z hz
  · exact range1083 z hz

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualS
