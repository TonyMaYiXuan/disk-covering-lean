module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.GradientRows

open Circuit
open scoped Matrix BigOperators

theorem e2_0 (z : Root.Vector) : gradient (chartMap z) 2 0 = v791 z := by
  rw [Circuit.Affines.a791]
  norm_num [gradient]

theorem e2_1 (z : Root.Vector) : gradient (chartMap z) 2 1 = v791 z := by
  rw [Circuit.Affines.a791]
  norm_num [gradient]

theorem e2_2 (z : Root.Vector) : gradient (chartMap z) 2 2 = v794 z := by
  rw [Circuit.Affines.a794]
  norm_num [gradient]
  ring

theorem e2_3 (z : Root.Vector) : gradient (chartMap z) 2 3 = v797 z := by
  rw [Circuit.Affines.a797]
  norm_num [gradient]
  ring

theorem e2_4 (z : Root.Vector) : gradient (chartMap z) 2 4 = v791 z := by
  rw [Circuit.Affines.a791]
  norm_num [gradient]

theorem e2_5 (z : Root.Vector) : gradient (chartMap z) 2 5 = v791 z := by
  rw [Circuit.Affines.a791]
  norm_num [gradient]

theorem e2_6 (z : Root.Vector) : gradient (chartMap z) 2 6 = v791 z := by
  rw [Circuit.Affines.a791]
  norm_num [gradient]

theorem e2_7 (z : Root.Vector) : gradient (chartMap z) 2 7 = v791 z := by
  rw [Circuit.Affines.a791]
  norm_num [gradient]

theorem e2_8 (z : Root.Vector) : gradient (chartMap z) 2 8 = v791 z := by
  rw [Circuit.Affines.a791]
  norm_num [gradient]

theorem e2_9 (z : Root.Vector) : gradient (chartMap z) 2 9 = v800 z := by
  rw [Circuit.Affines.a800]
  norm_num [gradient]
  ring

theorem e2_10 (z : Root.Vector) : gradient (chartMap z) 2 10 = v797 z := by
  rw [Circuit.Affines.a797]
  norm_num [gradient]
  ring

theorem e2_11 (z : Root.Vector) : gradient (chartMap z) 2 11 = v791 z := by
  rw [Circuit.Affines.a791]
  norm_num [gradient]

theorem e2_12 (z : Root.Vector) : gradient (chartMap z) 2 12 = v791 z := by
  rw [Circuit.Affines.a791]
  norm_num [gradient]

theorem e2_13 (z : Root.Vector) : gradient (chartMap z) 2 13 = v791 z := by
  rw [Circuit.Affines.a791]
  norm_num [gradient]

theorem e2_14 (z : Root.Vector) : gradient (chartMap z) 2 14 = v791 z := by
  rw [Circuit.Affines.a791]
  norm_num [gradient]

theorem e2_15 (z : Root.Vector) : gradient (chartMap z) 2 15 = v791 z := by
  rw [Circuit.Affines.a791]
  norm_num [gradient]

theorem e2_16 (z : Root.Vector) : gradient (chartMap z) 2 16 = v791 z := by
  rw [Circuit.Affines.a791]
  norm_num [gradient]

theorem e2_17 (z : Root.Vector) : gradient (chartMap z) 2 17 = v791 z := by
  rw [Circuit.Affines.a791]
  norm_num [gradient]

theorem e2_18 (z : Root.Vector) : gradient (chartMap z) 2 18 = v791 z := by
  rw [Circuit.Affines.a791]
  norm_num [gradient]

theorem e2_19 (z : Root.Vector) : gradient (chartMap z) 2 19 = v791 z := by
  rw [Circuit.Affines.a791]
  norm_num [gradient]

theorem e2_20 (z : Root.Vector) : gradient (chartMap z) 2 20 = v801 z := by
  rw [Circuit.Affines.a801]
  norm_num [gradient]

theorem row2 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 2 j = ((![v791 z, v791 z, v794 z, v797 z, v791 z, v791 z, v791 z, v791 z, v791 z, v800 z, v797 z, v791 z, v791 z, v791 z, v791 z, v791 z, v791 z, v791 z, v791 z, v791 z, v801 z] : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e2_0 z
  · exact e2_1 z
  · exact e2_2 z
  · exact e2_3 z
  · exact e2_4 z
  · exact e2_5 z
  · exact e2_6 z
  · exact e2_7 z
  · exact e2_8 z
  · exact e2_9 z
  · exact e2_10 z
  · exact e2_11 z
  · exact e2_12 z
  · exact e2_13 z
  · exact e2_14 z
  · exact e2_15 z
  · exact e2_16 z
  · exact e2_17 z
  · exact e2_18 z
  · exact e2_19 z
  · exact e2_20 z

end DiskCovering.N27.Upper.StressChart.GradientRows
