module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Data
public import DiskCovering.N27.Lower.Candidate.Stress.StressRanges
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualB

open scoped Matrix

theorem contains6 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 19) :
    Interval.Contains (boxes 6 j) ((![v753 z, v773 z, v791 z, v817 z, v833 z, v849 z, v868 z, v888 z, v906 z, v919 z, v936 z, v950 z, v970 z, v987 z, v1000 z, v1021 z, v1040 z, v1055 z, v1065 z] : Fin 19 → ℝ) j) := by
  fin_cases j
  · exact range753 z hz
  · exact range773 z hz
  · exact range791 z hz
  · exact range817 z hz
  · exact range833 z hz
  · exact range849 z hz
  · exact range868 z hz
  · exact range888 z hz
  · exact range906 z hz
  · exact range919 z hz
  · exact range936 z hz
  · exact range950 z hz
  · exact range970 z hz
  · exact range987 z hz
  · exact range1000 z hz
  · exact range1021 z hz
  · exact range1040 z hz
  · exact range1055 z hz
  · exact range1065 z hz

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualB
