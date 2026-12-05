module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.GradientRows

open Circuit
open scoped Matrix BigOperators

theorem e8_0 (z : Root.Vector) : gradient (chartMap z) 8 0 = v906 z := by
  rw [Circuit.Affines.a906]
  norm_num [gradient]

theorem e8_1 (z : Root.Vector) : gradient (chartMap z) 8 1 = v906 z := by
  rw [Circuit.Affines.a906]
  norm_num [gradient]

theorem e8_2 (z : Root.Vector) : gradient (chartMap z) 8 2 = v906 z := by
  rw [Circuit.Affines.a906]
  norm_num [gradient]

theorem e8_3 (z : Root.Vector) : gradient (chartMap z) 8 3 = v906 z := by
  rw [Circuit.Affines.a906]
  norm_num [gradient]

theorem e8_4 (z : Root.Vector) : gradient (chartMap z) 8 4 = v906 z := by
  rw [Circuit.Affines.a906]
  norm_num [gradient]

theorem e8_5 (z : Root.Vector) : gradient (chartMap z) 8 5 = v910 z := by
  rw [Circuit.Affines.a910]
  norm_num [gradient]
  ring

theorem e8_6 (z : Root.Vector) : gradient (chartMap z) 8 6 = v906 z := by
  rw [Circuit.Affines.a906]
  norm_num [gradient]

theorem e8_7 (z : Root.Vector) : gradient (chartMap z) 8 7 = v906 z := by
  rw [Circuit.Affines.a906]
  norm_num [gradient]

theorem e8_8 (z : Root.Vector) : gradient (chartMap z) 8 8 = v906 z := by
  rw [Circuit.Affines.a906]
  norm_num [gradient]

theorem e8_9 (z : Root.Vector) : gradient (chartMap z) 8 9 = v906 z := by
  rw [Circuit.Affines.a906]
  norm_num [gradient]

theorem e8_10 (z : Root.Vector) : gradient (chartMap z) 8 10 = v906 z := by
  rw [Circuit.Affines.a906]
  norm_num [gradient]

theorem e8_11 (z : Root.Vector) : gradient (chartMap z) 8 11 = v906 z := by
  rw [Circuit.Affines.a906]
  norm_num [gradient]

theorem e8_12 (z : Root.Vector) : gradient (chartMap z) 8 12 = v906 z := by
  rw [Circuit.Affines.a906]
  norm_num [gradient]

theorem e8_13 (z : Root.Vector) : gradient (chartMap z) 8 13 = v906 z := by
  rw [Circuit.Affines.a906]
  norm_num [gradient]

theorem e8_14 (z : Root.Vector) : gradient (chartMap z) 8 14 = v913 z := by
  rw [Circuit.Affines.a913]
  norm_num [gradient]
  ring

theorem e8_15 (z : Root.Vector) : gradient (chartMap z) 8 15 = v906 z := by
  rw [Circuit.Affines.a906]
  norm_num [gradient]

theorem e8_16 (z : Root.Vector) : gradient (chartMap z) 8 16 = v906 z := by
  rw [Circuit.Affines.a906]
  norm_num [gradient]

theorem e8_17 (z : Root.Vector) : gradient (chartMap z) 8 17 = v906 z := by
  rw [Circuit.Affines.a906]
  norm_num [gradient]

theorem e8_18 (z : Root.Vector) : gradient (chartMap z) 8 18 = v906 z := by
  rw [Circuit.Affines.a906]
  norm_num [gradient]

theorem e8_19 (z : Root.Vector) : gradient (chartMap z) 8 19 = v906 z := by
  rw [Circuit.Affines.a906]
  norm_num [gradient]

theorem e8_20 (z : Root.Vector) : gradient (chartMap z) 8 20 = v914 z := by
  rw [Circuit.Affines.a914]
  norm_num [gradient]

theorem row8 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 8 j = ((![v906 z, v906 z, v906 z, v906 z, v906 z, v910 z, v906 z, v906 z, v906 z, v906 z, v906 z, v906 z, v906 z, v906 z, v913 z, v906 z, v906 z, v906 z, v906 z, v906 z, v914 z] : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e8_0 z
  · exact e8_1 z
  · exact e8_2 z
  · exact e8_3 z
  · exact e8_4 z
  · exact e8_5 z
  · exact e8_6 z
  · exact e8_7 z
  · exact e8_8 z
  · exact e8_9 z
  · exact e8_10 z
  · exact e8_11 z
  · exact e8_12 z
  · exact e8_13 z
  · exact e8_14 z
  · exact e8_15 z
  · exact e8_16 z
  · exact e8_17 z
  · exact e8_18 z
  · exact e8_19 z
  · exact e8_20 z

end DiskCovering.N27.Upper.StressChart.GradientRows
