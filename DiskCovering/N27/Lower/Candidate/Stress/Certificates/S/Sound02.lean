module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data
public import DiskCovering.N27.Lower.Candidate.Stress.StressRanges
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualS

open scoped Matrix

theorem contains2 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 16) :
    Interval.Contains (boxes 2 j) ((![v1093 z, v1093 z, v1093 z, v1095 z, v1093 z, v1093 z, v1093 z, v1093 z, v1093 z, v1097 z, v1093 z, v1093 z, v1093 z, v1093 z, v1093 z, v1093 z] : Fin 16 → ℝ) j) := by
  fin_cases j
  · exact range1093 z hz
  · exact range1093 z hz
  · exact range1093 z hz
  · exact range1095 z hz
  · exact range1093 z hz
  · exact range1093 z hz
  · exact range1093 z hz
  · exact range1093 z hz
  · exact range1093 z hz
  · exact range1097 z hz
  · exact range1093 z hz
  · exact range1093 z hz
  · exact range1093 z hz
  · exact range1093 z hz
  · exact range1093 z hz
  · exact range1093 z hz

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualS
