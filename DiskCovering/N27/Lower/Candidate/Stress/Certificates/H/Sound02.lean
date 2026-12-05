module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Data
public import DiskCovering.N27.Lower.Candidate.Stress.StressRanges
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualH

open scoped Matrix

theorem contains2 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 5) :
    Interval.Contains (boxes 2 j) ((![v539 z, v539 z, v546 z, v539 z, v553 z] : Fin 5 → ℝ) j) := by
  fin_cases j
  · exact range539 z hz
  · exact range539 z hz
  · exact range546 z hz
  · exact range539 z hz
  · exact range553 z hz

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualH
