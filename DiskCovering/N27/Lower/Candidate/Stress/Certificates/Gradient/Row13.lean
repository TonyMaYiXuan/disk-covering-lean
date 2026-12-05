module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.GradientRows

open Circuit
open scoped Matrix BigOperators

theorem e13_0 (z : Root.Vector) : gradient (chartMap z) 13 0 = v981 z := by
  rw [Circuit.Affines.a981]
  norm_num [gradient]
  ring

theorem e13_1 (z : Root.Vector) : gradient (chartMap z) 13 1 = v985 z := by
  rw [Circuit.Affines.a985]
  norm_num [gradient]
  ring

theorem e13_2 (z : Root.Vector) : gradient (chartMap z) 13 2 = v987 z := by
  rw [Circuit.Affines.a987]
  norm_num [gradient]

theorem e13_3 (z : Root.Vector) : gradient (chartMap z) 13 3 = v987 z := by
  rw [Circuit.Affines.a987]
  norm_num [gradient]

theorem e13_4 (z : Root.Vector) : gradient (chartMap z) 13 4 = v987 z := by
  rw [Circuit.Affines.a987]
  norm_num [gradient]

theorem e13_5 (z : Root.Vector) : gradient (chartMap z) 13 5 = v987 z := by
  rw [Circuit.Affines.a987]
  norm_num [gradient]

theorem e13_6 (z : Root.Vector) : gradient (chartMap z) 13 6 = v987 z := by
  rw [Circuit.Affines.a987]
  norm_num [gradient]

theorem e13_7 (z : Root.Vector) : gradient (chartMap z) 13 7 = v987 z := by
  rw [Circuit.Affines.a987]
  norm_num [gradient]

theorem e13_8 (z : Root.Vector) : gradient (chartMap z) 13 8 = v987 z := by
  rw [Circuit.Affines.a987]
  norm_num [gradient]

theorem e13_9 (z : Root.Vector) : gradient (chartMap z) 13 9 = v987 z := by
  rw [Circuit.Affines.a987]
  norm_num [gradient]

theorem e13_10 (z : Root.Vector) : gradient (chartMap z) 13 10 = v987 z := by
  rw [Circuit.Affines.a987]
  norm_num [gradient]

theorem e13_11 (z : Root.Vector) : gradient (chartMap z) 13 11 = v987 z := by
  rw [Circuit.Affines.a987]
  norm_num [gradient]

theorem e13_12 (z : Root.Vector) : gradient (chartMap z) 13 12 = v987 z := by
  rw [Circuit.Affines.a987]
  norm_num [gradient]

theorem e13_13 (z : Root.Vector) : gradient (chartMap z) 13 13 = v987 z := by
  rw [Circuit.Affines.a987]
  norm_num [gradient]

theorem e13_14 (z : Root.Vector) : gradient (chartMap z) 13 14 = v987 z := by
  rw [Circuit.Affines.a987]
  norm_num [gradient]

theorem e13_15 (z : Root.Vector) : gradient (chartMap z) 13 15 = v987 z := by
  rw [Circuit.Affines.a987]
  norm_num [gradient]

theorem e13_16 (z : Root.Vector) : gradient (chartMap z) 13 16 = v990 z := by
  rw [Circuit.Affines.a990]
  norm_num [gradient]
  ring

theorem e13_17 (z : Root.Vector) : gradient (chartMap z) 13 17 = v993 z := by
  rw [Circuit.Affines.a993]
  norm_num [gradient]
  ring

theorem e13_18 (z : Root.Vector) : gradient (chartMap z) 13 18 = v987 z := by
  rw [Circuit.Affines.a987]
  norm_num [gradient]

theorem e13_19 (z : Root.Vector) : gradient (chartMap z) 13 19 = v987 z := by
  rw [Circuit.Affines.a987]
  norm_num [gradient]

theorem e13_20 (z : Root.Vector) : gradient (chartMap z) 13 20 = v994 z := by
  rw [Circuit.Affines.a994]
  norm_num [gradient]

theorem row13 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 13 j = ((![v981 z, v985 z, v987 z, v987 z, v987 z, v987 z, v987 z, v987 z, v987 z, v987 z, v987 z, v987 z, v987 z, v987 z, v987 z, v987 z, v990 z, v993 z, v987 z, v987 z, v994 z] : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e13_0 z
  · exact e13_1 z
  · exact e13_2 z
  · exact e13_3 z
  · exact e13_4 z
  · exact e13_5 z
  · exact e13_6 z
  · exact e13_7 z
  · exact e13_8 z
  · exact e13_9 z
  · exact e13_10 z
  · exact e13_11 z
  · exact e13_12 z
  · exact e13_13 z
  · exact e13_14 z
  · exact e13_15 z
  · exact e13_16 z
  · exact e13_17 z
  · exact e13_18 z
  · exact e13_19 z
  · exact e13_20 z

end DiskCovering.N27.Upper.StressChart.GradientRows
