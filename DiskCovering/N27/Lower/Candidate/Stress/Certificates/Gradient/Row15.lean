module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.GradientRows

open Circuit
open scoped Matrix BigOperators

theorem e15_0 (z : Root.Vector) : gradient (chartMap z) 15 0 = v1021 z := by
  rw [Circuit.Affines.a1021]
  norm_num [gradient]

theorem e15_1 (z : Root.Vector) : gradient (chartMap z) 15 1 = v1021 z := by
  rw [Circuit.Affines.a1021]
  norm_num [gradient]

theorem e15_2 (z : Root.Vector) : gradient (chartMap z) 15 2 = v1024 z := by
  rw [Circuit.Affines.a1024]
  norm_num [gradient]
  ring

theorem e15_3 (z : Root.Vector) : gradient (chartMap z) 15 3 = v1027 z := by
  rw [Circuit.Affines.a1027]
  norm_num [gradient]
  ring

theorem e15_4 (z : Root.Vector) : gradient (chartMap z) 15 4 = v1021 z := by
  rw [Circuit.Affines.a1021]
  norm_num [gradient]

theorem e15_5 (z : Root.Vector) : gradient (chartMap z) 15 5 = v1021 z := by
  rw [Circuit.Affines.a1021]
  norm_num [gradient]

theorem e15_6 (z : Root.Vector) : gradient (chartMap z) 15 6 = v1021 z := by
  rw [Circuit.Affines.a1021]
  norm_num [gradient]

theorem e15_7 (z : Root.Vector) : gradient (chartMap z) 15 7 = v1021 z := by
  rw [Circuit.Affines.a1021]
  norm_num [gradient]

theorem e15_8 (z : Root.Vector) : gradient (chartMap z) 15 8 = v1021 z := by
  rw [Circuit.Affines.a1021]
  norm_num [gradient]

theorem e15_9 (z : Root.Vector) : gradient (chartMap z) 15 9 = v1021 z := by
  rw [Circuit.Affines.a1021]
  norm_num [gradient]

theorem e15_10 (z : Root.Vector) : gradient (chartMap z) 15 10 = v1021 z := by
  rw [Circuit.Affines.a1021]
  norm_num [gradient]

theorem e15_11 (z : Root.Vector) : gradient (chartMap z) 15 11 = v1021 z := by
  rw [Circuit.Affines.a1021]
  norm_num [gradient]

theorem e15_12 (z : Root.Vector) : gradient (chartMap z) 15 12 = v1021 z := by
  rw [Circuit.Affines.a1021]
  norm_num [gradient]

theorem e15_13 (z : Root.Vector) : gradient (chartMap z) 15 13 = v1021 z := by
  rw [Circuit.Affines.a1021]
  norm_num [gradient]

theorem e15_14 (z : Root.Vector) : gradient (chartMap z) 15 14 = v1021 z := by
  rw [Circuit.Affines.a1021]
  norm_num [gradient]

theorem e15_15 (z : Root.Vector) : gradient (chartMap z) 15 15 = v1021 z := by
  rw [Circuit.Affines.a1021]
  norm_num [gradient]

theorem e15_16 (z : Root.Vector) : gradient (chartMap z) 15 16 = v1021 z := by
  rw [Circuit.Affines.a1021]
  norm_num [gradient]

theorem e15_17 (z : Root.Vector) : gradient (chartMap z) 15 17 = v1021 z := by
  rw [Circuit.Affines.a1021]
  norm_num [gradient]

theorem e15_18 (z : Root.Vector) : gradient (chartMap z) 15 18 = v1030 z := by
  rw [Circuit.Affines.a1030]
  norm_num [gradient]
  ring

theorem e15_19 (z : Root.Vector) : gradient (chartMap z) 15 19 = v1033 z := by
  rw [Circuit.Affines.a1033]
  norm_num [gradient]
  ring

theorem e15_20 (z : Root.Vector) : gradient (chartMap z) 15 20 = v1034 z := by
  rw [Circuit.Affines.a1034]
  norm_num [gradient]

theorem row15 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 15 j = ((![v1021 z, v1021 z, v1024 z, v1027 z, v1021 z, v1021 z, v1021 z, v1021 z, v1021 z, v1021 z, v1021 z, v1021 z, v1021 z, v1021 z, v1021 z, v1021 z, v1021 z, v1021 z, v1030 z, v1033 z, v1034 z] : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e15_0 z
  · exact e15_1 z
  · exact e15_2 z
  · exact e15_3 z
  · exact e15_4 z
  · exact e15_5 z
  · exact e15_6 z
  · exact e15_7 z
  · exact e15_8 z
  · exact e15_9 z
  · exact e15_10 z
  · exact e15_11 z
  · exact e15_12 z
  · exact e15_13 z
  · exact e15_14 z
  · exact e15_15 z
  · exact e15_16 z
  · exact e15_17 z
  · exact e15_18 z
  · exact e15_19 z
  · exact e15_20 z

end DiskCovering.N27.Upper.StressChart.GradientRows
