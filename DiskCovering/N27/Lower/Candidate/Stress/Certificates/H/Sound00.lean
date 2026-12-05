module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Data
public import DiskCovering.N27.Lower.Candidate.Stress.StressRanges
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualH

open scoped Matrix

theorem contains0 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 5) :
    Interval.Contains (boxes 0 j) ((![v484 z, v486 z, v486 z, v486 z, v488 z] : Fin 5 → ℝ) j) := by
  fin_cases j
  · exact range484 z hz
  · exact range486 z hz
  · exact range486 z hz
  · exact range486 z hz
  · exact range488 z hz

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualH
