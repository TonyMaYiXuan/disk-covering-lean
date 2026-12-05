module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data
public import DiskCovering.N27.Lower.Candidate.Stress.StressRanges
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualS

open scoped Matrix

theorem contains10 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 16) :
    Interval.Contains (boxes 10 j) ((![v1163 z, v1163 z, v1163 z, v1163 z, v1163 z, v1163 z, v1163 z, v1163 z, v1163 z, v1163 z, v1163 z, v1163 z, v1165 z, v1167 z, v1163 z, v1163 z] : Fin 16 → ℝ) j) := by
  fin_cases j
  · exact range1163 z hz
  · exact range1163 z hz
  · exact range1163 z hz
  · exact range1163 z hz
  · exact range1163 z hz
  · exact range1163 z hz
  · exact range1163 z hz
  · exact range1163 z hz
  · exact range1163 z hz
  · exact range1163 z hz
  · exact range1163 z hz
  · exact range1163 z hz
  · exact range1165 z hz
  · exact range1167 z hz
  · exact range1163 z hz
  · exact range1163 z hz

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualS
