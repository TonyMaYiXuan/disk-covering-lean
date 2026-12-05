module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.GradientRows

open Circuit
open scoped Matrix BigOperators

theorem e10_0 (z : Root.Vector) : gradient (chartMap z) 10 0 = v936 z := by
  rw [Circuit.Affines.a936]
  norm_num [gradient]

theorem e10_1 (z : Root.Vector) : gradient (chartMap z) 10 1 = v936 z := by
  rw [Circuit.Affines.a936]
  norm_num [gradient]

theorem e10_2 (z : Root.Vector) : gradient (chartMap z) 10 2 = v936 z := by
  rw [Circuit.Affines.a936]
  norm_num [gradient]

theorem e10_3 (z : Root.Vector) : gradient (chartMap z) 10 3 = v936 z := by
  rw [Circuit.Affines.a936]
  norm_num [gradient]

theorem e10_4 (z : Root.Vector) : gradient (chartMap z) 10 4 = v936 z := by
  rw [Circuit.Affines.a936]
  norm_num [gradient]

theorem e10_5 (z : Root.Vector) : gradient (chartMap z) 10 5 = v940 z := by
  rw [Circuit.Affines.a940]
  norm_num [gradient]
  ring

theorem e10_6 (z : Root.Vector) : gradient (chartMap z) 10 6 = v936 z := by
  rw [Circuit.Affines.a936]
  norm_num [gradient]

theorem e10_7 (z : Root.Vector) : gradient (chartMap z) 10 7 = v936 z := by
  rw [Circuit.Affines.a936]
  norm_num [gradient]

theorem e10_8 (z : Root.Vector) : gradient (chartMap z) 10 8 = v936 z := by
  rw [Circuit.Affines.a936]
  norm_num [gradient]

theorem e10_9 (z : Root.Vector) : gradient (chartMap z) 10 9 = v936 z := by
  rw [Circuit.Affines.a936]
  norm_num [gradient]

theorem e10_10 (z : Root.Vector) : gradient (chartMap z) 10 10 = v936 z := by
  rw [Circuit.Affines.a936]
  norm_num [gradient]

theorem e10_11 (z : Root.Vector) : gradient (chartMap z) 10 11 = v936 z := by
  rw [Circuit.Affines.a936]
  norm_num [gradient]

theorem e10_12 (z : Root.Vector) : gradient (chartMap z) 10 12 = v936 z := by
  rw [Circuit.Affines.a936]
  norm_num [gradient]

theorem e10_13 (z : Root.Vector) : gradient (chartMap z) 10 13 = v936 z := by
  rw [Circuit.Affines.a936]
  norm_num [gradient]

theorem e10_14 (z : Root.Vector) : gradient (chartMap z) 10 14 = v936 z := by
  rw [Circuit.Affines.a936]
  norm_num [gradient]

theorem e10_15 (z : Root.Vector) : gradient (chartMap z) 10 15 = v940 z := by
  rw [Circuit.Affines.a940]
  norm_num [gradient]
  ring

theorem e10_16 (z : Root.Vector) : gradient (chartMap z) 10 16 = v936 z := by
  rw [Circuit.Affines.a936]
  norm_num [gradient]

theorem e10_17 (z : Root.Vector) : gradient (chartMap z) 10 17 = v936 z := by
  rw [Circuit.Affines.a936]
  norm_num [gradient]

theorem e10_18 (z : Root.Vector) : gradient (chartMap z) 10 18 = v936 z := by
  rw [Circuit.Affines.a936]
  norm_num [gradient]

theorem e10_19 (z : Root.Vector) : gradient (chartMap z) 10 19 = v936 z := by
  rw [Circuit.Affines.a936]
  norm_num [gradient]

theorem e10_20 (z : Root.Vector) : gradient (chartMap z) 10 20 = v941 z := by
  rw [Circuit.Affines.a941]
  norm_num [gradient]

theorem row10 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 10 j = ((![v936 z, v936 z, v936 z, v936 z, v936 z, v940 z, v936 z, v936 z, v936 z, v936 z, v936 z, v936 z, v936 z, v936 z, v936 z, v940 z, v936 z, v936 z, v936 z, v936 z, v941 z] : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e10_0 z
  · exact e10_1 z
  · exact e10_2 z
  · exact e10_3 z
  · exact e10_4 z
  · exact e10_5 z
  · exact e10_6 z
  · exact e10_7 z
  · exact e10_8 z
  · exact e10_9 z
  · exact e10_10 z
  · exact e10_11 z
  · exact e10_12 z
  · exact e10_13 z
  · exact e10_14 z
  · exact e10_15 z
  · exact e10_16 z
  · exact e10_17 z
  · exact e10_18 z
  · exact e10_19 z
  · exact e10_20 z

end DiskCovering.N27.Upper.StressChart.GradientRows
