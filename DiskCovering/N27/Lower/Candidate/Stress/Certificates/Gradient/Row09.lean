module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.GradientRows

open Circuit
open scoped Matrix BigOperators

theorem e9_0 (z : Root.Vector) : gradient (chartMap z) 9 0 = v919 z := by
  rw [Circuit.Affines.a919]
  norm_num [gradient]

theorem e9_1 (z : Root.Vector) : gradient (chartMap z) 9 1 = v919 z := by
  rw [Circuit.Affines.a919]
  norm_num [gradient]

theorem e9_2 (z : Root.Vector) : gradient (chartMap z) 9 2 = v919 z := by
  rw [Circuit.Affines.a919]
  norm_num [gradient]

theorem e9_3 (z : Root.Vector) : gradient (chartMap z) 9 3 = v919 z := by
  rw [Circuit.Affines.a919]
  norm_num [gradient]

theorem e9_4 (z : Root.Vector) : gradient (chartMap z) 9 4 = v919 z := by
  rw [Circuit.Affines.a919]
  norm_num [gradient]

theorem e9_5 (z : Root.Vector) : gradient (chartMap z) 9 5 = v919 z := by
  rw [Circuit.Affines.a919]
  norm_num [gradient]

theorem e9_6 (z : Root.Vector) : gradient (chartMap z) 9 6 = v919 z := by
  rw [Circuit.Affines.a919]
  norm_num [gradient]

theorem e9_7 (z : Root.Vector) : gradient (chartMap z) 9 7 = v919 z := by
  rw [Circuit.Affines.a919]
  norm_num [gradient]

theorem e9_8 (z : Root.Vector) : gradient (chartMap z) 9 8 = v922 z := by
  rw [Circuit.Affines.a922]
  norm_num [gradient]
  ring

theorem e9_9 (z : Root.Vector) : gradient (chartMap z) 9 9 = v919 z := by
  rw [Circuit.Affines.a919]
  norm_num [gradient]

theorem e9_10 (z : Root.Vector) : gradient (chartMap z) 9 10 = v919 z := by
  rw [Circuit.Affines.a919]
  norm_num [gradient]

theorem e9_11 (z : Root.Vector) : gradient (chartMap z) 9 11 = v919 z := by
  rw [Circuit.Affines.a919]
  norm_num [gradient]

theorem e9_12 (z : Root.Vector) : gradient (chartMap z) 9 12 = v919 z := by
  rw [Circuit.Affines.a919]
  norm_num [gradient]

theorem e9_13 (z : Root.Vector) : gradient (chartMap z) 9 13 = v919 z := by
  rw [Circuit.Affines.a919]
  norm_num [gradient]

theorem e9_14 (z : Root.Vector) : gradient (chartMap z) 9 14 = v925 z := by
  rw [Circuit.Affines.a925]
  norm_num [gradient]
  ring

theorem e9_15 (z : Root.Vector) : gradient (chartMap z) 9 15 = v919 z := by
  rw [Circuit.Affines.a919]
  norm_num [gradient]

theorem e9_16 (z : Root.Vector) : gradient (chartMap z) 9 16 = v919 z := by
  rw [Circuit.Affines.a919]
  norm_num [gradient]

theorem e9_17 (z : Root.Vector) : gradient (chartMap z) 9 17 = v919 z := by
  rw [Circuit.Affines.a919]
  norm_num [gradient]

theorem e9_18 (z : Root.Vector) : gradient (chartMap z) 9 18 = v919 z := by
  rw [Circuit.Affines.a919]
  norm_num [gradient]

theorem e9_19 (z : Root.Vector) : gradient (chartMap z) 9 19 = v919 z := by
  rw [Circuit.Affines.a919]
  norm_num [gradient]

theorem e9_20 (z : Root.Vector) : gradient (chartMap z) 9 20 = v926 z := by
  rw [Circuit.Affines.a926]
  norm_num [gradient]

theorem row9 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 9 j = ((![v919 z, v919 z, v919 z, v919 z, v919 z, v919 z, v919 z, v919 z, v922 z, v919 z, v919 z, v919 z, v919 z, v919 z, v925 z, v919 z, v919 z, v919 z, v919 z, v919 z, v926 z] : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e9_0 z
  · exact e9_1 z
  · exact e9_2 z
  · exact e9_3 z
  · exact e9_4 z
  · exact e9_5 z
  · exact e9_6 z
  · exact e9_7 z
  · exact e9_8 z
  · exact e9_9 z
  · exact e9_10 z
  · exact e9_11 z
  · exact e9_12 z
  · exact e9_13 z
  · exact e9_14 z
  · exact e9_15 z
  · exact e9_16 z
  · exact e9_17 z
  · exact e9_18 z
  · exact e9_19 z
  · exact e9_20 z

end DiskCovering.N27.Upper.StressChart.GradientRows
