module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.GradientRows

open Circuit
open scoped Matrix BigOperators

theorem e17_0 (z : Root.Vector) : gradient (chartMap z) 17 0 = v1055 z := by
  rw [Circuit.Affines.a1055]
  norm_num [gradient]

theorem e17_1 (z : Root.Vector) : gradient (chartMap z) 17 1 = v1055 z := by
  rw [Circuit.Affines.a1055]
  norm_num [gradient]

theorem e17_2 (z : Root.Vector) : gradient (chartMap z) 17 2 = v1055 z := by
  rw [Circuit.Affines.a1055]
  norm_num [gradient]

theorem e17_3 (z : Root.Vector) : gradient (chartMap z) 17 3 = v1055 z := by
  rw [Circuit.Affines.a1055]
  norm_num [gradient]

theorem e17_4 (z : Root.Vector) : gradient (chartMap z) 17 4 = v1055 z := by
  rw [Circuit.Affines.a1055]
  norm_num [gradient]

theorem e17_5 (z : Root.Vector) : gradient (chartMap z) 17 5 = v1055 z := by
  rw [Circuit.Affines.a1055]
  norm_num [gradient]

theorem e17_6 (z : Root.Vector) : gradient (chartMap z) 17 6 = v1055 z := by
  rw [Circuit.Affines.a1055]
  norm_num [gradient]

theorem e17_7 (z : Root.Vector) : gradient (chartMap z) 17 7 = v1055 z := by
  rw [Circuit.Affines.a1055]
  norm_num [gradient]

theorem e17_8 (z : Root.Vector) : gradient (chartMap z) 17 8 = v1055 z := by
  rw [Circuit.Affines.a1055]
  norm_num [gradient]

theorem e17_9 (z : Root.Vector) : gradient (chartMap z) 17 9 = v1055 z := by
  rw [Circuit.Affines.a1055]
  norm_num [gradient]

theorem e17_10 (z : Root.Vector) : gradient (chartMap z) 17 10 = v1055 z := by
  rw [Circuit.Affines.a1055]
  norm_num [gradient]

theorem e17_11 (z : Root.Vector) : gradient (chartMap z) 17 11 = v1055 z := by
  rw [Circuit.Affines.a1055]
  norm_num [gradient]

theorem e17_12 (z : Root.Vector) : gradient (chartMap z) 17 12 = v1055 z := by
  rw [Circuit.Affines.a1055]
  norm_num [gradient]

theorem e17_13 (z : Root.Vector) : gradient (chartMap z) 17 13 = v1055 z := by
  rw [Circuit.Affines.a1055]
  norm_num [gradient]

theorem e17_14 (z : Root.Vector) : gradient (chartMap z) 17 14 = v1055 z := by
  rw [Circuit.Affines.a1055]
  norm_num [gradient]

theorem e17_15 (z : Root.Vector) : gradient (chartMap z) 17 15 = v1055 z := by
  rw [Circuit.Affines.a1055]
  norm_num [gradient]

theorem e17_16 (z : Root.Vector) : gradient (chartMap z) 17 16 = v1058 z := by
  rw [Circuit.Affines.a1058]
  norm_num [gradient]

theorem e17_17 (z : Root.Vector) : gradient (chartMap z) 17 17 = v1061 z := by
  rw [Circuit.Affines.a1061]
  norm_num [gradient]

theorem e17_18 (z : Root.Vector) : gradient (chartMap z) 17 18 = v1055 z := by
  rw [Circuit.Affines.a1055]
  norm_num [gradient]

theorem e17_19 (z : Root.Vector) : gradient (chartMap z) 17 19 = v1055 z := by
  rw [Circuit.Affines.a1055]
  norm_num [gradient]

theorem e17_20 (z : Root.Vector) : gradient (chartMap z) 17 20 = v1055 z := by
  rw [Circuit.Affines.a1055]
  norm_num [gradient]

theorem row17 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 17 j = ((![v1055 z, v1055 z, v1055 z, v1055 z, v1055 z, v1055 z, v1055 z, v1055 z, v1055 z, v1055 z, v1055 z, v1055 z, v1055 z, v1055 z, v1055 z, v1055 z, v1058 z, v1061 z, v1055 z, v1055 z, v1055 z] : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e17_0 z
  · exact e17_1 z
  · exact e17_2 z
  · exact e17_3 z
  · exact e17_4 z
  · exact e17_5 z
  · exact e17_6 z
  · exact e17_7 z
  · exact e17_8 z
  · exact e17_9 z
  · exact e17_10 z
  · exact e17_11 z
  · exact e17_12 z
  · exact e17_13 z
  · exact e17_14 z
  · exact e17_15 z
  · exact e17_16 z
  · exact e17_17 z
  · exact e17_18 z
  · exact e17_19 z
  · exact e17_20 z

end DiskCovering.N27.Upper.StressChart.GradientRows
