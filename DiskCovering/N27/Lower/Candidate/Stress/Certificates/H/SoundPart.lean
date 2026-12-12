module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Data
public import DiskCovering.N27.Lower.Candidate.Stress.StressRanges
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Upper.StressChart.Circuit.ResidualH
open Links.Upper.StressChart.Circuit (range484 range486 range488)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v484 v486 v488)

open scoped Matrix

theorem contains0 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 5) :
    Exact.Interval.Contains (boxes 0 j) ((![v484 z, v486 z, v486 z, v486 z, v488 z] : Fin 5 → ℝ) j) := by
  fin_cases j
  · exact range484 z hz
  · exact range486 z hz
  · exact range486 z hz
  · exact range486 z hz
  · exact range488 z hz

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Upper.StressChart.Circuit.ResidualH
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Upper.StressChart.Circuit.ResidualH
open Links.Upper.StressChart.Circuit (range491 range493 range495 range497)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v491 v493 v495 v497)

open scoped Matrix

theorem contains1 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 5) :
    Exact.Interval.Contains (boxes 1 j) ((![v491 z, v493 z, v495 z, v495 z, v497 z] : Fin 5 → ℝ) j) := by
  fin_cases j
  · exact range491 z hz
  · exact range493 z hz
  · exact range495 z hz
  · exact range495 z hz
  · exact range497 z hz

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Upper.StressChart.Circuit.ResidualH
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Upper.StressChart.Circuit.ResidualH
open Links.Upper.StressChart.Circuit (range539 range546 range553)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v539 v546 v553)

open scoped Matrix

theorem contains2 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 5) :
    Exact.Interval.Contains (boxes 2 j) ((![v539 z, v539 z, v546 z, v539 z, v553 z] : Fin 5 → ℝ) j) := by
  fin_cases j
  · exact range539 z hz
  · exact range539 z hz
  · exact range546 z hz
  · exact range539 z hz
  · exact range553 z hz

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Upper.StressChart.Circuit.ResidualH
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Upper.StressChart.Circuit.ResidualH
open Links.Upper.StressChart.Circuit (range180 range187 range189)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v180 v187 v189)

open scoped Matrix

theorem contains3 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 5) :
    Exact.Interval.Contains (boxes 3 j) ((![v180 z, v180 z, v180 z, v187 z, v189 z] : Fin 5 → ℝ) j) := by
  fin_cases j
  · exact range180 z hz
  · exact range180 z hz
  · exact range180 z hz
  · exact range187 z hz
  · exact range189 z hz

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Upper.StressChart.Circuit.ResidualH
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Upper.StressChart.Circuit.ResidualH
open Links.Upper.StressChart.Circuit (range10 range133)
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v10 v133)

open scoped Matrix

theorem contains4 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 5) :
    Exact.Interval.Contains (boxes 4 j) ((![v133 z, v133 z, v133 z, v133 z, v10 z] : Fin 5 → ℝ) j) := by
  fin_cases j
  · exact range133 z hz
  · exact range133 z hz
  · exact range133 z hz
  · exact range133 z hz
  · exact range10 z hz

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Upper.StressChart.Circuit.ResidualH
end
