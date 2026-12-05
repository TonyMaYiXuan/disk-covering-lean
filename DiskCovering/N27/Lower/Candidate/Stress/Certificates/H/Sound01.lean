module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Data
public import DiskCovering.N27.Lower.Candidate.Stress.StressRanges
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualH

open scoped Matrix

theorem contains1 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 5) :
    Interval.Contains (boxes 1 j) ((![v491 z, v493 z, v495 z, v495 z, v497 z] : Fin 5 → ℝ) j) := by
  fin_cases j
  · exact range491 z hz
  · exact range493 z hz
  · exact range495 z hz
  · exact range495 z hz
  · exact range497 z hz

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualH
