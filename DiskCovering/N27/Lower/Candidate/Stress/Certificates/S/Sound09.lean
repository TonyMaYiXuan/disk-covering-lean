module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data
public import DiskCovering.N27.Lower.Candidate.Stress.StressRanges
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualS

open scoped Matrix

theorem contains9 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 16) :
    Interval.Contains (boxes 9 j) ((![v1151 z, v1155 z, v1155 z, v1155 z, v1155 z, v1155 z, v1155 z, v1155 z, v1155 z, v1155 z, v1155 z, v1155 z, v1157 z, v1159 z, v1155 z, v1155 z] : Fin 16 → ℝ) j) := by
  fin_cases j
  · exact range1151 z hz
  · exact range1155 z hz
  · exact range1155 z hz
  · exact range1155 z hz
  · exact range1155 z hz
  · exact range1155 z hz
  · exact range1155 z hz
  · exact range1155 z hz
  · exact range1155 z hz
  · exact range1155 z hz
  · exact range1155 z hz
  · exact range1155 z hz
  · exact range1157 z hz
  · exact range1159 z hz
  · exact range1155 z hz
  · exact range1155 z hz

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualS
