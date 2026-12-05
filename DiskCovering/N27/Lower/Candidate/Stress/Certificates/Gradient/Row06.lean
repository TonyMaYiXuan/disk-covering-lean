module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.GradientRows

open Circuit
open scoped Matrix BigOperators

theorem e6_0 (z : Root.Vector) : gradient (chartMap z) 6 0 = v868 z := by
  rw [Circuit.Affines.a868]
  norm_num [gradient]

theorem e6_1 (z : Root.Vector) : gradient (chartMap z) 6 1 = v868 z := by
  rw [Circuit.Affines.a868]
  norm_num [gradient]

theorem e6_2 (z : Root.Vector) : gradient (chartMap z) 6 2 = v868 z := by
  rw [Circuit.Affines.a868]
  norm_num [gradient]

theorem e6_3 (z : Root.Vector) : gradient (chartMap z) 6 3 = v868 z := by
  rw [Circuit.Affines.a868]
  norm_num [gradient]

theorem e6_4 (z : Root.Vector) : gradient (chartMap z) 6 4 = v872 z := by
  rw [Circuit.Affines.a872]
  norm_num [gradient]
  ring

theorem e6_5 (z : Root.Vector) : gradient (chartMap z) 6 5 = v868 z := by
  rw [Circuit.Affines.a868]
  norm_num [gradient]

theorem e6_6 (z : Root.Vector) : gradient (chartMap z) 6 6 = v868 z := by
  rw [Circuit.Affines.a868]
  norm_num [gradient]

theorem e6_7 (z : Root.Vector) : gradient (chartMap z) 6 7 = v868 z := by
  rw [Circuit.Affines.a868]
  norm_num [gradient]

theorem e6_8 (z : Root.Vector) : gradient (chartMap z) 6 8 = v868 z := by
  rw [Circuit.Affines.a868]
  norm_num [gradient]

theorem e6_9 (z : Root.Vector) : gradient (chartMap z) 6 9 = v868 z := by
  rw [Circuit.Affines.a868]
  norm_num [gradient]

theorem e6_10 (z : Root.Vector) : gradient (chartMap z) 6 10 = v868 z := by
  rw [Circuit.Affines.a868]
  norm_num [gradient]

theorem e6_11 (z : Root.Vector) : gradient (chartMap z) 6 11 = v868 z := by
  rw [Circuit.Affines.a868]
  norm_num [gradient]

theorem e6_12 (z : Root.Vector) : gradient (chartMap z) 6 12 = v868 z := by
  rw [Circuit.Affines.a868]
  norm_num [gradient]

theorem e6_13 (z : Root.Vector) : gradient (chartMap z) 6 13 = v877 z := by
  rw [Circuit.Affines.a877]
  norm_num [gradient]
  ring

theorem e6_14 (z : Root.Vector) : gradient (chartMap z) 6 14 = v868 z := by
  rw [Circuit.Affines.a868]
  norm_num [gradient]

theorem e6_15 (z : Root.Vector) : gradient (chartMap z) 6 15 = v868 z := by
  rw [Circuit.Affines.a868]
  norm_num [gradient]

theorem e6_16 (z : Root.Vector) : gradient (chartMap z) 6 16 = v868 z := by
  rw [Circuit.Affines.a868]
  norm_num [gradient]

theorem e6_17 (z : Root.Vector) : gradient (chartMap z) 6 17 = v868 z := by
  rw [Circuit.Affines.a868]
  norm_num [gradient]

theorem e6_18 (z : Root.Vector) : gradient (chartMap z) 6 18 = v868 z := by
  rw [Circuit.Affines.a868]
  norm_num [gradient]

theorem e6_19 (z : Root.Vector) : gradient (chartMap z) 6 19 = v868 z := by
  rw [Circuit.Affines.a868]
  norm_num [gradient]

theorem e6_20 (z : Root.Vector) : gradient (chartMap z) 6 20 = v878 z := by
  rw [Circuit.Affines.a878]
  norm_num [gradient]

theorem row6 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 6 j = ((![v868 z, v868 z, v868 z, v868 z, v872 z, v868 z, v868 z, v868 z, v868 z, v868 z, v868 z, v868 z, v868 z, v877 z, v868 z, v868 z, v868 z, v868 z, v868 z, v868 z, v878 z] : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e6_0 z
  · exact e6_1 z
  · exact e6_2 z
  · exact e6_3 z
  · exact e6_4 z
  · exact e6_5 z
  · exact e6_6 z
  · exact e6_7 z
  · exact e6_8 z
  · exact e6_9 z
  · exact e6_10 z
  · exact e6_11 z
  · exact e6_12 z
  · exact e6_13 z
  · exact e6_14 z
  · exact e6_15 z
  · exact e6_16 z
  · exact e6_17 z
  · exact e6_18 z
  · exact e6_19 z
  · exact e6_20 z

end DiskCovering.N27.Upper.StressChart.GradientRows
