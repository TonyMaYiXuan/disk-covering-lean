module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data
public import DiskCovering.N27.Lower.Candidate.Stress.StressRanges
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualS

open scoped Matrix

theorem contains8 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 16) :
    Interval.Contains (boxes 8 j) ((![v1143 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z] : Fin 16 → ℝ) j) := by
  fin_cases j
  · exact range1143 z hz
  · exact range1147 z hz
  · exact range1147 z hz
  · exact range1147 z hz
  · exact range1147 z hz
  · exact range1147 z hz
  · exact range1147 z hz
  · exact range1147 z hz
  · exact range1147 z hz
  · exact range1147 z hz
  · exact range1147 z hz
  · exact range1147 z hz
  · exact range1147 z hz
  · exact range1147 z hz
  · exact range1147 z hz
  · exact range1147 z hz

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualS
