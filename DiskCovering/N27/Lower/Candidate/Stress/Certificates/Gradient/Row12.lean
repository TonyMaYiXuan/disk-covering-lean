module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.GradientRows

open Circuit
open scoped Matrix BigOperators

theorem e12_0 (z : Root.Vector) : gradient (chartMap z) 12 0 = v964 z := by
  rw [Circuit.Affines.a964]
  norm_num [gradient]
  ring

theorem e12_1 (z : Root.Vector) : gradient (chartMap z) 12 1 = v968 z := by
  rw [Circuit.Affines.a968]
  norm_num [gradient]

theorem e12_2 (z : Root.Vector) : gradient (chartMap z) 12 2 = v970 z := by
  rw [Circuit.Affines.a970]
  norm_num [gradient]

theorem e12_3 (z : Root.Vector) : gradient (chartMap z) 12 3 = v970 z := by
  rw [Circuit.Affines.a970]
  norm_num [gradient]

theorem e12_4 (z : Root.Vector) : gradient (chartMap z) 12 4 = v970 z := by
  rw [Circuit.Affines.a970]
  norm_num [gradient]

theorem e12_5 (z : Root.Vector) : gradient (chartMap z) 12 5 = v970 z := by
  rw [Circuit.Affines.a970]
  norm_num [gradient]

theorem e12_6 (z : Root.Vector) : gradient (chartMap z) 12 6 = v970 z := by
  rw [Circuit.Affines.a970]
  norm_num [gradient]

theorem e12_7 (z : Root.Vector) : gradient (chartMap z) 12 7 = v970 z := by
  rw [Circuit.Affines.a970]
  norm_num [gradient]

theorem e12_8 (z : Root.Vector) : gradient (chartMap z) 12 8 = v970 z := by
  rw [Circuit.Affines.a970]
  norm_num [gradient]

theorem e12_9 (z : Root.Vector) : gradient (chartMap z) 12 9 = v970 z := by
  rw [Circuit.Affines.a970]
  norm_num [gradient]

theorem e12_10 (z : Root.Vector) : gradient (chartMap z) 12 10 = v970 z := by
  rw [Circuit.Affines.a970]
  norm_num [gradient]

theorem e12_11 (z : Root.Vector) : gradient (chartMap z) 12 11 = v970 z := by
  rw [Circuit.Affines.a970]
  norm_num [gradient]

theorem e12_12 (z : Root.Vector) : gradient (chartMap z) 12 12 = v970 z := by
  rw [Circuit.Affines.a970]
  norm_num [gradient]

theorem e12_13 (z : Root.Vector) : gradient (chartMap z) 12 13 = v970 z := by
  rw [Circuit.Affines.a970]
  norm_num [gradient]

theorem e12_14 (z : Root.Vector) : gradient (chartMap z) 12 14 = v970 z := by
  rw [Circuit.Affines.a970]
  norm_num [gradient]

theorem e12_15 (z : Root.Vector) : gradient (chartMap z) 12 15 = v970 z := by
  rw [Circuit.Affines.a970]
  norm_num [gradient]

theorem e12_16 (z : Root.Vector) : gradient (chartMap z) 12 16 = v970 z := by
  rw [Circuit.Affines.a970]
  norm_num [gradient]

theorem e12_17 (z : Root.Vector) : gradient (chartMap z) 12 17 = v970 z := by
  rw [Circuit.Affines.a970]
  norm_num [gradient]

theorem e12_18 (z : Root.Vector) : gradient (chartMap z) 12 18 = v970 z := by
  rw [Circuit.Affines.a970]
  norm_num [gradient]

theorem e12_19 (z : Root.Vector) : gradient (chartMap z) 12 19 = v970 z := by
  rw [Circuit.Affines.a970]
  norm_num [gradient]

theorem e12_20 (z : Root.Vector) : gradient (chartMap z) 12 20 = v971 z := by
  rw [Circuit.Affines.a971]
  norm_num [gradient]

theorem row12 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 12 j = ((![v964 z, v968 z, v970 z, v970 z, v970 z, v970 z, v970 z, v970 z, v970 z, v970 z, v970 z, v970 z, v970 z, v970 z, v970 z, v970 z, v970 z, v970 z, v970 z, v970 z, v971 z] : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e12_0 z
  · exact e12_1 z
  · exact e12_2 z
  · exact e12_3 z
  · exact e12_4 z
  · exact e12_5 z
  · exact e12_6 z
  · exact e12_7 z
  · exact e12_8 z
  · exact e12_9 z
  · exact e12_10 z
  · exact e12_11 z
  · exact e12_12 z
  · exact e12_13 z
  · exact e12_14 z
  · exact e12_15 z
  · exact e12_16 z
  · exact e12_17 z
  · exact e12_18 z
  · exact e12_19 z
  · exact e12_20 z

end DiskCovering.N27.Upper.StressChart.GradientRows
