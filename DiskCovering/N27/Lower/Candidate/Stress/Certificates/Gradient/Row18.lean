module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.GradientRows

open Circuit
open scoped Matrix BigOperators

theorem e18_0 (z : Root.Vector) : gradient (chartMap z) 18 0 = v1065 z := by
  rw [Circuit.Affines.a1065]
  norm_num [gradient]

theorem e18_1 (z : Root.Vector) : gradient (chartMap z) 18 1 = v1065 z := by
  rw [Circuit.Affines.a1065]
  norm_num [gradient]

theorem e18_2 (z : Root.Vector) : gradient (chartMap z) 18 2 = v1065 z := by
  rw [Circuit.Affines.a1065]
  norm_num [gradient]

theorem e18_3 (z : Root.Vector) : gradient (chartMap z) 18 3 = v1065 z := by
  rw [Circuit.Affines.a1065]
  norm_num [gradient]

theorem e18_4 (z : Root.Vector) : gradient (chartMap z) 18 4 = v1065 z := by
  rw [Circuit.Affines.a1065]
  norm_num [gradient]

theorem e18_5 (z : Root.Vector) : gradient (chartMap z) 18 5 = v1065 z := by
  rw [Circuit.Affines.a1065]
  norm_num [gradient]

theorem e18_6 (z : Root.Vector) : gradient (chartMap z) 18 6 = v1065 z := by
  rw [Circuit.Affines.a1065]
  norm_num [gradient]

theorem e18_7 (z : Root.Vector) : gradient (chartMap z) 18 7 = v1065 z := by
  rw [Circuit.Affines.a1065]
  norm_num [gradient]

theorem e18_8 (z : Root.Vector) : gradient (chartMap z) 18 8 = v1065 z := by
  rw [Circuit.Affines.a1065]
  norm_num [gradient]

theorem e18_9 (z : Root.Vector) : gradient (chartMap z) 18 9 = v1065 z := by
  rw [Circuit.Affines.a1065]
  norm_num [gradient]

theorem e18_10 (z : Root.Vector) : gradient (chartMap z) 18 10 = v1065 z := by
  rw [Circuit.Affines.a1065]
  norm_num [gradient]

theorem e18_11 (z : Root.Vector) : gradient (chartMap z) 18 11 = v1065 z := by
  rw [Circuit.Affines.a1065]
  norm_num [gradient]

theorem e18_12 (z : Root.Vector) : gradient (chartMap z) 18 12 = v1065 z := by
  rw [Circuit.Affines.a1065]
  norm_num [gradient]

theorem e18_13 (z : Root.Vector) : gradient (chartMap z) 18 13 = v1065 z := by
  rw [Circuit.Affines.a1065]
  norm_num [gradient]

theorem e18_14 (z : Root.Vector) : gradient (chartMap z) 18 14 = v1065 z := by
  rw [Circuit.Affines.a1065]
  norm_num [gradient]

theorem e18_15 (z : Root.Vector) : gradient (chartMap z) 18 15 = v1065 z := by
  rw [Circuit.Affines.a1065]
  norm_num [gradient]

theorem e18_16 (z : Root.Vector) : gradient (chartMap z) 18 16 = v1065 z := by
  rw [Circuit.Affines.a1065]
  norm_num [gradient]

theorem e18_17 (z : Root.Vector) : gradient (chartMap z) 18 17 = v1065 z := by
  rw [Circuit.Affines.a1065]
  norm_num [gradient]

theorem e18_18 (z : Root.Vector) : gradient (chartMap z) 18 18 = v1068 z := by
  rw [Circuit.Affines.a1068]
  norm_num [gradient]

theorem e18_19 (z : Root.Vector) : gradient (chartMap z) 18 19 = v1071 z := by
  rw [Circuit.Affines.a1071]
  norm_num [gradient]

theorem e18_20 (z : Root.Vector) : gradient (chartMap z) 18 20 = v1065 z := by
  rw [Circuit.Affines.a1065]
  norm_num [gradient]

theorem row18 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 18 j = ((![v1065 z, v1065 z, v1065 z, v1065 z, v1065 z, v1065 z, v1065 z, v1065 z, v1065 z, v1065 z, v1065 z, v1065 z, v1065 z, v1065 z, v1065 z, v1065 z, v1065 z, v1065 z, v1068 z, v1071 z, v1065 z] : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e18_0 z
  · exact e18_1 z
  · exact e18_2 z
  · exact e18_3 z
  · exact e18_4 z
  · exact e18_5 z
  · exact e18_6 z
  · exact e18_7 z
  · exact e18_8 z
  · exact e18_9 z
  · exact e18_10 z
  · exact e18_11 z
  · exact e18_12 z
  · exact e18_13 z
  · exact e18_14 z
  · exact e18_15 z
  · exact e18_16 z
  · exact e18_17 z
  · exact e18_18 z
  · exact e18_19 z
  · exact e18_20 z

end DiskCovering.N27.Upper.StressChart.GradientRows
