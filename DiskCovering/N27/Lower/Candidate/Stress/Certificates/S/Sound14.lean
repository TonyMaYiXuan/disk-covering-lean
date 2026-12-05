module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data
public import DiskCovering.N27.Lower.Candidate.Stress.StressRanges
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualS

open scoped Matrix

theorem contains14 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 16) :
    Interval.Contains (boxes 14 j) ((![v1232 z, v1236 z, v1239 z, v1240 z, v1240 z, v1240 z, v1241 z, v1242 z, v1240 z, v1240 z, v1240 z, v1240 z, v1245 z, v1239 z, v1240 z, v1240 z] : Fin 16 → ℝ) j) := by
  fin_cases j
  · exact range1232 z hz
  · exact range1236 z hz
  · exact range1239 z hz
  · exact range1240 z hz
  · exact range1240 z hz
  · exact range1240 z hz
  · exact range1241 z hz
  · exact range1242 z hz
  · exact range1240 z hz
  · exact range1240 z hz
  · exact range1240 z hz
  · exact range1240 z hz
  · exact range1245 z hz
  · exact range1239 z hz
  · exact range1240 z hz
  · exact range1240 z hz

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualS
