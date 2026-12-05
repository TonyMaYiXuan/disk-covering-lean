module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.S.Data
public import DiskCovering.N27.Lower.Candidate.Stress.StressRanges
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.ResidualS

open scoped Matrix

theorem contains15 (z : Root.Vector) (hz : Root.InBox z) (j : Fin 16) :
    Interval.Contains (boxes 15 j) ((![v1251 z, v1255 z, v1258 z, v1259 z, v1259 z, v1259 z, v1260 z, v1261 z, v1259 z, v1259 z, v1259 z, v1259 z, v1259 z, v1259 z, v1264 z, v1267 z] : Fin 16 → ℝ) j) := by
  fin_cases j
  · exact range1251 z hz
  · exact range1255 z hz
  · exact range1258 z hz
  · exact range1259 z hz
  · exact range1259 z hz
  · exact range1259 z hz
  · exact range1260 z hz
  · exact range1261 z hz
  · exact range1259 z hz
  · exact range1259 z hz
  · exact range1259 z hz
  · exact range1259 z hz
  · exact range1259 z hz
  · exact range1259 z hz
  · exact range1264 z hz
  · exact range1267 z hz

end DiskCovering.N27.Upper.StressChart.Circuit.ResidualS
