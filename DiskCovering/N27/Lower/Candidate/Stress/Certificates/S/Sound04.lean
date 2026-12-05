module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data
public import DiskCovering.N27.Lower.Candidate.Stress.StressRanges
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualS

open scoped Matrix

theorem contains4 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 16) :
    Interval.Contains (boxes 4 j) ((![v1111 z, v1111 z, v1111 z, v1111 z, v1111 z, v1111 z, v1111 z, v1111 z, v1111 z, v1111 z, v1115 z, v1111 z, v1111 z, v1111 z, v1111 z, v1111 z] : Fin 16 → ℝ) j) := by
  fin_cases j
  · exact range1111 z hz
  · exact range1111 z hz
  · exact range1111 z hz
  · exact range1111 z hz
  · exact range1111 z hz
  · exact range1111 z hz
  · exact range1111 z hz
  · exact range1111 z hz
  · exact range1111 z hz
  · exact range1111 z hz
  · exact range1115 z hz
  · exact range1111 z hz
  · exact range1111 z hz
  · exact range1111 z hz
  · exact range1111 z hz
  · exact range1111 z hz

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualS
