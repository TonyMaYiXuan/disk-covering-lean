module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data
public import DiskCovering.N27.Lower.Candidate.Stress.StressRanges
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualS

open scoped Matrix

theorem contains13 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 16) :
    Interval.Contains (boxes 13 j) ((![v1205 z, v1209 z, v1209 z, v1209 z, v1215 z, v1209 z, v1217 z, v1219 z, v1222 z, v1209 z, v1209 z, v1209 z, v1209 z, v1209 z, v1209 z, v1209 z] : Fin 16 → ℝ) j) := by
  fin_cases j
  · exact range1205 z hz
  · exact range1209 z hz
  · exact range1209 z hz
  · exact range1209 z hz
  · exact range1215 z hz
  · exact range1209 z hz
  · exact range1217 z hz
  · exact range1219 z hz
  · exact range1222 z hz
  · exact range1209 z hz
  · exact range1209 z hz
  · exact range1209 z hz
  · exact range1209 z hz
  · exact range1209 z hz
  · exact range1209 z hz
  · exact range1209 z hz

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualS
