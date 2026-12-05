module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data
public import DiskCovering.N27.Lower.Candidate.Stress.StressRanges
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualS

open scoped Matrix

theorem contains11 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 16) :
    Interval.Contains (boxes 11 j) ((![v1169 z, v1169 z, v1169 z, v1169 z, v1169 z, v1169 z, v1169 z, v1169 z, v1169 z, v1169 z, v1169 z, v1169 z, v1169 z, v1169 z, v1171 z, v1173 z] : Fin 16 → ℝ) j) := by
  fin_cases j
  · exact range1169 z hz
  · exact range1169 z hz
  · exact range1169 z hz
  · exact range1169 z hz
  · exact range1169 z hz
  · exact range1169 z hz
  · exact range1169 z hz
  · exact range1169 z hz
  · exact range1169 z hz
  · exact range1169 z hz
  · exact range1169 z hz
  · exact range1169 z hz
  · exact range1169 z hz
  · exact range1169 z hz
  · exact range1171 z hz
  · exact range1173 z hz

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualS
