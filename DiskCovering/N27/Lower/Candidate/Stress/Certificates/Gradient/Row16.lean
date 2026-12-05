module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.GradientRows

open Circuit
open scoped Matrix BigOperators

theorem e16_0 (z : Root.Vector) : gradient (chartMap z) 16 0 = v1040 z := by
  rw [Circuit.Affines.a1040]
  norm_num [gradient]

theorem e16_1 (z : Root.Vector) : gradient (chartMap z) 16 1 = v1040 z := by
  rw [Circuit.Affines.a1040]
  norm_num [gradient]

theorem e16_2 (z : Root.Vector) : gradient (chartMap z) 16 2 = v1040 z := by
  rw [Circuit.Affines.a1040]
  norm_num [gradient]

theorem e16_3 (z : Root.Vector) : gradient (chartMap z) 16 3 = v1040 z := by
  rw [Circuit.Affines.a1040]
  norm_num [gradient]

theorem e16_4 (z : Root.Vector) : gradient (chartMap z) 16 4 = v1044 z := by
  rw [Circuit.Affines.a1044]
  norm_num [gradient]
  ring

theorem e16_5 (z : Root.Vector) : gradient (chartMap z) 16 5 = v1040 z := by
  rw [Circuit.Affines.a1040]
  norm_num [gradient]

theorem e16_6 (z : Root.Vector) : gradient (chartMap z) 16 6 = v1040 z := by
  rw [Circuit.Affines.a1040]
  norm_num [gradient]

theorem e16_7 (z : Root.Vector) : gradient (chartMap z) 16 7 = v1040 z := by
  rw [Circuit.Affines.a1040]
  norm_num [gradient]

theorem e16_8 (z : Root.Vector) : gradient (chartMap z) 16 8 = v1040 z := by
  rw [Circuit.Affines.a1040]
  norm_num [gradient]

theorem e16_9 (z : Root.Vector) : gradient (chartMap z) 16 9 = v1040 z := by
  rw [Circuit.Affines.a1040]
  norm_num [gradient]

theorem e16_10 (z : Root.Vector) : gradient (chartMap z) 16 10 = v1040 z := by
  rw [Circuit.Affines.a1040]
  norm_num [gradient]

theorem e16_11 (z : Root.Vector) : gradient (chartMap z) 16 11 = v1040 z := by
  rw [Circuit.Affines.a1040]
  norm_num [gradient]

theorem e16_12 (z : Root.Vector) : gradient (chartMap z) 16 12 = v1040 z := by
  rw [Circuit.Affines.a1040]
  norm_num [gradient]

theorem e16_13 (z : Root.Vector) : gradient (chartMap z) 16 13 = v1040 z := by
  rw [Circuit.Affines.a1040]
  norm_num [gradient]

theorem e16_14 (z : Root.Vector) : gradient (chartMap z) 16 14 = v1040 z := by
  rw [Circuit.Affines.a1040]
  norm_num [gradient]

theorem e16_15 (z : Root.Vector) : gradient (chartMap z) 16 15 = v1040 z := by
  rw [Circuit.Affines.a1040]
  norm_num [gradient]

theorem e16_16 (z : Root.Vector) : gradient (chartMap z) 16 16 = v1040 z := by
  rw [Circuit.Affines.a1040]
  norm_num [gradient]

theorem e16_17 (z : Root.Vector) : gradient (chartMap z) 16 17 = v1040 z := by
  rw [Circuit.Affines.a1040]
  norm_num [gradient]

theorem e16_18 (z : Root.Vector) : gradient (chartMap z) 16 18 = v1047 z := by
  rw [Circuit.Affines.a1047]
  norm_num [gradient]
  ring

theorem e16_19 (z : Root.Vector) : gradient (chartMap z) 16 19 = v1050 z := by
  rw [Circuit.Affines.a1050]
  norm_num [gradient]
  ring

theorem e16_20 (z : Root.Vector) : gradient (chartMap z) 16 20 = v1051 z := by
  rw [Circuit.Affines.a1051]
  norm_num [gradient]

theorem row16 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 16 j = ((![v1040 z, v1040 z, v1040 z, v1040 z, v1044 z, v1040 z, v1040 z, v1040 z, v1040 z, v1040 z, v1040 z, v1040 z, v1040 z, v1040 z, v1040 z, v1040 z, v1040 z, v1040 z, v1047 z, v1050 z, v1051 z] : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e16_0 z
  · exact e16_1 z
  · exact e16_2 z
  · exact e16_3 z
  · exact e16_4 z
  · exact e16_5 z
  · exact e16_6 z
  · exact e16_7 z
  · exact e16_8 z
  · exact e16_9 z
  · exact e16_10 z
  · exact e16_11 z
  · exact e16_12 z
  · exact e16_13 z
  · exact e16_14 z
  · exact e16_15 z
  · exact e16_16 z
  · exact e16_17 z
  · exact e16_18 z
  · exact e16_19 z
  · exact e16_20 z

end DiskCovering.N27.Upper.StressChart.GradientRows
