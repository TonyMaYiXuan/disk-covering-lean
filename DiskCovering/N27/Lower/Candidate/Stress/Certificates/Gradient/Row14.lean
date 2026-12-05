module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.GradientRows

open Circuit
open scoped Matrix BigOperators

theorem e14_0 (z : Root.Vector) : gradient (chartMap z) 14 0 = v1000 z := by
  rw [Circuit.Affines.a1000]
  norm_num [gradient]

theorem e14_1 (z : Root.Vector) : gradient (chartMap z) 14 1 = v1000 z := by
  rw [Circuit.Affines.a1000]
  norm_num [gradient]

theorem e14_2 (z : Root.Vector) : gradient (chartMap z) 14 2 = v1003 z := by
  rw [Circuit.Affines.a1003]
  norm_num [gradient]
  ring

theorem e14_3 (z : Root.Vector) : gradient (chartMap z) 14 3 = v1006 z := by
  rw [Circuit.Affines.a1006]
  norm_num [gradient]
  ring

theorem e14_4 (z : Root.Vector) : gradient (chartMap z) 14 4 = v1000 z := by
  rw [Circuit.Affines.a1000]
  norm_num [gradient]

theorem e14_5 (z : Root.Vector) : gradient (chartMap z) 14 5 = v1000 z := by
  rw [Circuit.Affines.a1000]
  norm_num [gradient]

theorem e14_6 (z : Root.Vector) : gradient (chartMap z) 14 6 = v1000 z := by
  rw [Circuit.Affines.a1000]
  norm_num [gradient]

theorem e14_7 (z : Root.Vector) : gradient (chartMap z) 14 7 = v1000 z := by
  rw [Circuit.Affines.a1000]
  norm_num [gradient]

theorem e14_8 (z : Root.Vector) : gradient (chartMap z) 14 8 = v1000 z := by
  rw [Circuit.Affines.a1000]
  norm_num [gradient]

theorem e14_9 (z : Root.Vector) : gradient (chartMap z) 14 9 = v1000 z := by
  rw [Circuit.Affines.a1000]
  norm_num [gradient]

theorem e14_10 (z : Root.Vector) : gradient (chartMap z) 14 10 = v1000 z := by
  rw [Circuit.Affines.a1000]
  norm_num [gradient]

theorem e14_11 (z : Root.Vector) : gradient (chartMap z) 14 11 = v1000 z := by
  rw [Circuit.Affines.a1000]
  norm_num [gradient]

theorem e14_12 (z : Root.Vector) : gradient (chartMap z) 14 12 = v1000 z := by
  rw [Circuit.Affines.a1000]
  norm_num [gradient]

theorem e14_13 (z : Root.Vector) : gradient (chartMap z) 14 13 = v1000 z := by
  rw [Circuit.Affines.a1000]
  norm_num [gradient]

theorem e14_14 (z : Root.Vector) : gradient (chartMap z) 14 14 = v1000 z := by
  rw [Circuit.Affines.a1000]
  norm_num [gradient]

theorem e14_15 (z : Root.Vector) : gradient (chartMap z) 14 15 = v1000 z := by
  rw [Circuit.Affines.a1000]
  norm_num [gradient]

theorem e14_16 (z : Root.Vector) : gradient (chartMap z) 14 16 = v1009 z := by
  rw [Circuit.Affines.a1009]
  norm_num [gradient]
  ring

theorem e14_17 (z : Root.Vector) : gradient (chartMap z) 14 17 = v1006 z := by
  rw [Circuit.Affines.a1006]
  norm_num [gradient]
  ring

theorem e14_18 (z : Root.Vector) : gradient (chartMap z) 14 18 = v1000 z := by
  rw [Circuit.Affines.a1000]
  norm_num [gradient]

theorem e14_19 (z : Root.Vector) : gradient (chartMap z) 14 19 = v1000 z := by
  rw [Circuit.Affines.a1000]
  norm_num [gradient]

theorem e14_20 (z : Root.Vector) : gradient (chartMap z) 14 20 = v1010 z := by
  rw [Circuit.Affines.a1010]
  norm_num [gradient]

theorem row14 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 14 j = ((![v1000 z, v1000 z, v1003 z, v1006 z, v1000 z, v1000 z, v1000 z, v1000 z, v1000 z, v1000 z, v1000 z, v1000 z, v1000 z, v1000 z, v1000 z, v1000 z, v1009 z, v1006 z, v1000 z, v1000 z, v1010 z] : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e14_0 z
  · exact e14_1 z
  · exact e14_2 z
  · exact e14_3 z
  · exact e14_4 z
  · exact e14_5 z
  · exact e14_6 z
  · exact e14_7 z
  · exact e14_8 z
  · exact e14_9 z
  · exact e14_10 z
  · exact e14_11 z
  · exact e14_12 z
  · exact e14_13 z
  · exact e14_14 z
  · exact e14_15 z
  · exact e14_16 z
  · exact e14_17 z
  · exact e14_18 z
  · exact e14_19 z
  · exact e14_20 z

end DiskCovering.N27.Upper.StressChart.GradientRows
