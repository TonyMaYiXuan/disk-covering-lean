module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.GradientRows

open Circuit
open scoped Matrix BigOperators

theorem e4_0 (z : Root.Vector) : gradient (chartMap z) 4 0 = v830 z := by
  rw [Circuit.Affines.a830]
  norm_num [gradient]

theorem e4_1 (z : Root.Vector) : gradient (chartMap z) 4 1 = v830 z := by
  rw [Circuit.Affines.a830]
  norm_num [gradient]

theorem e4_2 (z : Root.Vector) : gradient (chartMap z) 4 2 = v830 z := by
  rw [Circuit.Affines.a830]
  norm_num [gradient]

theorem e4_3 (z : Root.Vector) : gradient (chartMap z) 4 3 = v830 z := by
  rw [Circuit.Affines.a830]
  norm_num [gradient]

theorem e4_4 (z : Root.Vector) : gradient (chartMap z) 4 4 = v830 z := by
  rw [Circuit.Affines.a830]
  norm_num [gradient]

theorem e4_5 (z : Root.Vector) : gradient (chartMap z) 4 5 = v830 z := by
  rw [Circuit.Affines.a830]
  norm_num [gradient]

theorem e4_6 (z : Root.Vector) : gradient (chartMap z) 4 6 = v833 z := by
  rw [Circuit.Affines.a833]
  norm_num [gradient]
  ring

theorem e4_7 (z : Root.Vector) : gradient (chartMap z) 4 7 = v836 z := by
  rw [Circuit.Affines.a836]
  norm_num [gradient]
  ring

theorem e4_8 (z : Root.Vector) : gradient (chartMap z) 4 8 = v830 z := by
  rw [Circuit.Affines.a830]
  norm_num [gradient]

theorem e4_9 (z : Root.Vector) : gradient (chartMap z) 4 9 = v830 z := by
  rw [Circuit.Affines.a830]
  norm_num [gradient]

theorem e4_10 (z : Root.Vector) : gradient (chartMap z) 4 10 = v830 z := by
  rw [Circuit.Affines.a830]
  norm_num [gradient]

theorem e4_11 (z : Root.Vector) : gradient (chartMap z) 4 11 = v839 z := by
  rw [Circuit.Affines.a839]
  norm_num [gradient]
  ring

theorem e4_12 (z : Root.Vector) : gradient (chartMap z) 4 12 = v842 z := by
  rw [Circuit.Affines.a842]
  norm_num [gradient]
  ring

theorem e4_13 (z : Root.Vector) : gradient (chartMap z) 4 13 = v830 z := by
  rw [Circuit.Affines.a830]
  norm_num [gradient]

theorem e4_14 (z : Root.Vector) : gradient (chartMap z) 4 14 = v830 z := by
  rw [Circuit.Affines.a830]
  norm_num [gradient]

theorem e4_15 (z : Root.Vector) : gradient (chartMap z) 4 15 = v830 z := by
  rw [Circuit.Affines.a830]
  norm_num [gradient]

theorem e4_16 (z : Root.Vector) : gradient (chartMap z) 4 16 = v830 z := by
  rw [Circuit.Affines.a830]
  norm_num [gradient]

theorem e4_17 (z : Root.Vector) : gradient (chartMap z) 4 17 = v830 z := by
  rw [Circuit.Affines.a830]
  norm_num [gradient]

theorem e4_18 (z : Root.Vector) : gradient (chartMap z) 4 18 = v830 z := by
  rw [Circuit.Affines.a830]
  norm_num [gradient]

theorem e4_19 (z : Root.Vector) : gradient (chartMap z) 4 19 = v830 z := by
  rw [Circuit.Affines.a830]
  norm_num [gradient]

theorem e4_20 (z : Root.Vector) : gradient (chartMap z) 4 20 = v843 z := by
  rw [Circuit.Affines.a843]
  norm_num [gradient]

theorem row4 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 4 j = ((![v830 z, v830 z, v830 z, v830 z, v830 z, v830 z, v833 z, v836 z, v830 z, v830 z, v830 z, v839 z, v842 z, v830 z, v830 z, v830 z, v830 z, v830 z, v830 z, v830 z, v843 z] : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e4_0 z
  · exact e4_1 z
  · exact e4_2 z
  · exact e4_3 z
  · exact e4_4 z
  · exact e4_5 z
  · exact e4_6 z
  · exact e4_7 z
  · exact e4_8 z
  · exact e4_9 z
  · exact e4_10 z
  · exact e4_11 z
  · exact e4_12 z
  · exact e4_13 z
  · exact e4_14 z
  · exact e4_15 z
  · exact e4_16 z
  · exact e4_17 z
  · exact e4_18 z
  · exact e4_19 z
  · exact e4_20 z

end DiskCovering.N27.Upper.StressChart.GradientRows
