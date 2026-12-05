module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Data
public import DiskCovering.N27.Lower.Candidate.Stress.StressRanges
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualH

open scoped Matrix

theorem contains4 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 5) :
    Interval.Contains (boxes 4 j) ((![v133 z, v133 z, v133 z, v133 z, v10 z] : Fin 5 → ℝ) j) := by
  fin_cases j
  · exact range133 z hz
  · exact range133 z hz
  · exact range133 z hz
  · exact range133 z hz
  · exact range10 z hz

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualH
