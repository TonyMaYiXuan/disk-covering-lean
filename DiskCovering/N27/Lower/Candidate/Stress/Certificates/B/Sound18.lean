module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.B.Data
public import DiskCovering.N27.Lower.Candidate.Stress.StressRanges
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualB

open scoped Matrix

theorem contains18 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 19) :
    Interval.Contains (boxes 18 j) ((![v762 z, v783 z, v801 z, v824 z, v843 z, v859 z, v878 z, v896 z, v914 z, v926 z, v941 z, v958 z, v971 z, v994 z, v1010 z, v1034 z, v1051 z, v1055 z, v1065 z] : Fin 19 → ℝ) j) := by
  fin_cases j
  · exact range762 z hz
  · exact range783 z hz
  · exact range801 z hz
  · exact range824 z hz
  · exact range843 z hz
  · exact range859 z hz
  · exact range878 z hz
  · exact range896 z hz
  · exact range914 z hz
  · exact range926 z hz
  · exact range941 z hz
  · exact range958 z hz
  · exact range971 z hz
  · exact range994 z hz
  · exact range1010 z hz
  · exact range1034 z hz
  · exact range1051 z hz
  · exact range1055 z hz
  · exact range1065 z hz

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualB
