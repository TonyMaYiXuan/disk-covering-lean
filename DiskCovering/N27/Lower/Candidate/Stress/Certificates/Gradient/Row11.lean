module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.GradientRows

open Circuit
open scoped Matrix BigOperators

theorem e11_0 (z : Root.Vector) : gradient (chartMap z) 11 0 = v947 z := by
  rw [Circuit.Affines.a947]
  norm_num [gradient]

theorem e11_1 (z : Root.Vector) : gradient (chartMap z) 11 1 = v947 z := by
  rw [Circuit.Affines.a947]
  norm_num [gradient]

theorem e11_2 (z : Root.Vector) : gradient (chartMap z) 11 2 = v947 z := by
  rw [Circuit.Affines.a947]
  norm_num [gradient]

theorem e11_3 (z : Root.Vector) : gradient (chartMap z) 11 3 = v947 z := by
  rw [Circuit.Affines.a947]
  norm_num [gradient]

theorem e11_4 (z : Root.Vector) : gradient (chartMap z) 11 4 = v947 z := by
  rw [Circuit.Affines.a947]
  norm_num [gradient]

theorem e11_5 (z : Root.Vector) : gradient (chartMap z) 11 5 = v947 z := by
  rw [Circuit.Affines.a947]
  norm_num [gradient]

theorem e11_6 (z : Root.Vector) : gradient (chartMap z) 11 6 = v950 z := by
  rw [Circuit.Affines.a950]
  norm_num [gradient]
  ring

theorem e11_7 (z : Root.Vector) : gradient (chartMap z) 11 7 = v953 z := by
  rw [Circuit.Affines.a953]
  norm_num [gradient]
  ring

theorem e11_8 (z : Root.Vector) : gradient (chartMap z) 11 8 = v947 z := by
  rw [Circuit.Affines.a947]
  norm_num [gradient]

theorem e11_9 (z : Root.Vector) : gradient (chartMap z) 11 9 = v947 z := by
  rw [Circuit.Affines.a947]
  norm_num [gradient]

theorem e11_10 (z : Root.Vector) : gradient (chartMap z) 11 10 = v947 z := by
  rw [Circuit.Affines.a947]
  norm_num [gradient]

theorem e11_11 (z : Root.Vector) : gradient (chartMap z) 11 11 = v947 z := by
  rw [Circuit.Affines.a947]
  norm_num [gradient]

theorem e11_12 (z : Root.Vector) : gradient (chartMap z) 11 12 = v947 z := by
  rw [Circuit.Affines.a947]
  norm_num [gradient]

theorem e11_13 (z : Root.Vector) : gradient (chartMap z) 11 13 = v947 z := by
  rw [Circuit.Affines.a947]
  norm_num [gradient]

theorem e11_14 (z : Root.Vector) : gradient (chartMap z) 11 14 = v947 z := by
  rw [Circuit.Affines.a947]
  norm_num [gradient]

theorem e11_15 (z : Root.Vector) : gradient (chartMap z) 11 15 = v957 z := by
  rw [Circuit.Affines.a957]
  norm_num [gradient]
  ring

theorem e11_16 (z : Root.Vector) : gradient (chartMap z) 11 16 = v947 z := by
  rw [Circuit.Affines.a947]
  norm_num [gradient]

theorem e11_17 (z : Root.Vector) : gradient (chartMap z) 11 17 = v947 z := by
  rw [Circuit.Affines.a947]
  norm_num [gradient]

theorem e11_18 (z : Root.Vector) : gradient (chartMap z) 11 18 = v947 z := by
  rw [Circuit.Affines.a947]
  norm_num [gradient]

theorem e11_19 (z : Root.Vector) : gradient (chartMap z) 11 19 = v947 z := by
  rw [Circuit.Affines.a947]
  norm_num [gradient]

theorem e11_20 (z : Root.Vector) : gradient (chartMap z) 11 20 = v958 z := by
  rw [Circuit.Affines.a958]
  norm_num [gradient]

theorem row11 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 11 j = ((![v947 z, v947 z, v947 z, v947 z, v947 z, v947 z, v950 z, v953 z, v947 z, v947 z, v947 z, v947 z, v947 z, v947 z, v947 z, v957 z, v947 z, v947 z, v947 z, v947 z, v958 z] : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e11_0 z
  · exact e11_1 z
  · exact e11_2 z
  · exact e11_3 z
  · exact e11_4 z
  · exact e11_5 z
  · exact e11_6 z
  · exact e11_7 z
  · exact e11_8 z
  · exact e11_9 z
  · exact e11_10 z
  · exact e11_11 z
  · exact e11_12 z
  · exact e11_13 z
  · exact e11_14 z
  · exact e11_15 z
  · exact e11_16 z
  · exact e11_17 z
  · exact e11_18 z
  · exact e11_19 z
  · exact e11_20 z

end DiskCovering.N27.Upper.StressChart.GradientRows
