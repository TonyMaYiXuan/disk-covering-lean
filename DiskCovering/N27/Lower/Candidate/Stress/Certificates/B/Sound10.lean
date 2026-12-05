module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Data
public import DiskCovering.N27.Lower.Candidate.Stress.StressRanges
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualB

open scoped Matrix

theorem contains10 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 19) :
    Interval.Contains (boxes 10 j) ((![v760 z, v782 z, v797 z, v817 z, v830 z, v849 z, v868 z, v885 z, v906 z, v919 z, v936 z, v947 z, v970 z, v987 z, v1000 z, v1021 z, v1040 z, v1055 z, v1065 z] : Fin 19 → ℝ) j) := by
  fin_cases j
  · exact range760 z hz
  · exact range782 z hz
  · exact range797 z hz
  · exact range817 z hz
  · exact range830 z hz
  · exact range849 z hz
  · exact range868 z hz
  · exact range885 z hz
  · exact range906 z hz
  · exact range919 z hz
  · exact range936 z hz
  · exact range947 z hz
  · exact range970 z hz
  · exact range987 z hz
  · exact range1000 z hz
  · exact range1021 z hz
  · exact range1040 z hz
  · exact range1055 z hz
  · exact range1065 z hz

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualB
