module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Sound00
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Sound01
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Sound02
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Sound03
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Sound04
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.H.Checks
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualH

open scoped Matrix

noncomputable def entries (z : Root.Vector) : Matrix (Fin 5) (Fin 5) ℝ :=
  ![![v484 z, v486 z, v486 z, v486 z, v488 z], ![v491 z, v493 z, v495 z, v495 z, v497 z], ![v539 z, v539 z, v546 z, v539 z, v553 z], ![v180 z, v180 z, v180 z, v187 z, v189 z], ![v133 z, v133 z, v133 z, v133 z, v10 z]]

theorem entries_contained (z : Root.Vector) (hz : Root.InBox z) (i j : Fin 5) :
    Interval.Contains (boxes i j) (entries z i j) := by
  fin_cases i
  · exact contains0 z hz j
  · exact contains1 z hz j
  · exact contains2 z hz j
  · exact contains3 z hz j
  · exact contains4 z hz j

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualH
