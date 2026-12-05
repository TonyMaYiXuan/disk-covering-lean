module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Data
public import DiskCovering.N27.Lower.Candidate.Stress.StressRanges
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualB

open scoped Matrix

theorem contains0 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 19) :
    Interval.Contains (boxes 0 j) ((![v746 z, v770 z, v791 z, v811 z, v830 z, v849 z, v868 z, v885 z, v906 z, v919 z, v936 z, v947 z, v964 z, v981 z, v1000 z, v1021 z, v1040 z, v1055 z, v1065 z] : Fin 19 → ℝ) j) := by
  fin_cases j
  · exact range746 z hz
  · exact range770 z hz
  · exact range791 z hz
  · exact range811 z hz
  · exact range830 z hz
  · exact range849 z hz
  · exact range868 z hz
  · exact range885 z hz
  · exact range906 z hz
  · exact range919 z hz
  · exact range936 z hz
  · exact range947 z hz
  · exact range964 z hz
  · exact range981 z hz
  · exact range1000 z hz
  · exact range1021 z hz
  · exact range1040 z hz
  · exact range1055 z hz
  · exact range1065 z hz

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualB
