module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data
public import DiskCovering.N27.Lower.Candidate.Stress.StressRanges
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualS

open scoped Matrix

theorem contains3 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 16) :
    Interval.Contains (boxes 3 j) ((![v1101 z, v1101 z, v1101 z, v1101 z, v1105 z, v1101 z, v1101 z, v1101 z, v1101 z, v1107 z, v1101 z, v1101 z, v1101 z, v1101 z, v1101 z, v1101 z] : Fin 16 → ℝ) j) := by
  fin_cases j
  · exact range1101 z hz
  · exact range1101 z hz
  · exact range1101 z hz
  · exact range1101 z hz
  · exact range1105 z hz
  · exact range1101 z hz
  · exact range1101 z hz
  · exact range1101 z hz
  · exact range1101 z hz
  · exact range1107 z hz
  · exact range1101 z hz
  · exact range1101 z hz
  · exact range1101 z hz
  · exact range1101 z hz
  · exact range1101 z hz
  · exact range1101 z hz

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualS
