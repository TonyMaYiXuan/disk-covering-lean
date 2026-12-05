module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Data
public import DiskCovering.N27.Lower.Candidate.Stress.StressRanges
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualH

open scoped Matrix

theorem contains3 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 5) :
    Interval.Contains (boxes 3 j) ((![v180 z, v180 z, v180 z, v187 z, v189 z] : Fin 5 → ℝ) j) := by
  fin_cases j
  · exact range180 z hz
  · exact range180 z hz
  · exact range180 z hz
  · exact range187 z hz
  · exact range189 z hz

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualH
