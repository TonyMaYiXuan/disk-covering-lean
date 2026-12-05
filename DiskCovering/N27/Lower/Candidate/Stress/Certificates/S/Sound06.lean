module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data
public import DiskCovering.N27.Lower.Candidate.Stress.StressRanges
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualS

open scoped Matrix

theorem contains6 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 16) :
    Interval.Contains (boxes 6 j) ((![v1127 z, v1127 z, v1127 z, v1127 z, v1127 z, v1127 z, v1127 z, v1127 z, v1127 z, v1127 z, v1127 z, v1129 z, v1127 z, v1127 z, v1127 z, v1127 z] : Fin 16 → ℝ) j) := by
  fin_cases j
  · exact range1127 z hz
  · exact range1127 z hz
  · exact range1127 z hz
  · exact range1127 z hz
  · exact range1127 z hz
  · exact range1127 z hz
  · exact range1127 z hz
  · exact range1127 z hz
  · exact range1127 z hz
  · exact range1127 z hz
  · exact range1127 z hz
  · exact range1129 z hz
  · exact range1127 z hz
  · exact range1127 z hz
  · exact range1127 z hz
  · exact range1127 z hz

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualS
