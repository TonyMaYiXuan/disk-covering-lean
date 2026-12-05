module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data
public import DiskCovering.N27.Lower.Candidate.Stress.StressRanges
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualS

open scoped Matrix

theorem contains12 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 16) :
    Interval.Contains (boxes 12 j) ((![v1177 z, v1183 z, v1183 z, v1183 z, v1187 z, v1183 z, v1189 z, v1191 z, v1194 z, v1183 z, v1183 z, v1183 z, v1183 z, v1183 z, v1183 z, v1183 z] : Fin 16 → ℝ) j) := by
  fin_cases j
  · exact range1177 z hz
  · exact range1183 z hz
  · exact range1183 z hz
  · exact range1183 z hz
  · exact range1187 z hz
  · exact range1183 z hz
  · exact range1189 z hz
  · exact range1191 z hz
  · exact range1194 z hz
  · exact range1183 z hz
  · exact range1183 z hz
  · exact range1183 z hz
  · exact range1183 z hz
  · exact range1183 z hz
  · exact range1183 z hz
  · exact range1183 z hz

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualS
