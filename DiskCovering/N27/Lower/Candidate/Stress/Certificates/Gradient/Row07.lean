module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.GradientRows

open Circuit
open scoped Matrix BigOperators

theorem e7_0 (z : Root.Vector) : gradient (chartMap z) 7 0 = v885 z := by
  rw [Circuit.Affines.a885]
  norm_num [gradient]

theorem e7_1 (z : Root.Vector) : gradient (chartMap z) 7 1 = v885 z := by
  rw [Circuit.Affines.a885]
  norm_num [gradient]

theorem e7_2 (z : Root.Vector) : gradient (chartMap z) 7 2 = v885 z := by
  rw [Circuit.Affines.a885]
  norm_num [gradient]

theorem e7_3 (z : Root.Vector) : gradient (chartMap z) 7 3 = v885 z := by
  rw [Circuit.Affines.a885]
  norm_num [gradient]

theorem e7_4 (z : Root.Vector) : gradient (chartMap z) 7 4 = v885 z := by
  rw [Circuit.Affines.a885]
  norm_num [gradient]

theorem e7_5 (z : Root.Vector) : gradient (chartMap z) 7 5 = v885 z := by
  rw [Circuit.Affines.a885]
  norm_num [gradient]

theorem e7_6 (z : Root.Vector) : gradient (chartMap z) 7 6 = v888 z := by
  rw [Circuit.Affines.a888]
  norm_num [gradient]
  ring

theorem e7_7 (z : Root.Vector) : gradient (chartMap z) 7 7 = v891 z := by
  rw [Circuit.Affines.a891]
  norm_num [gradient]
  ring

theorem e7_8 (z : Root.Vector) : gradient (chartMap z) 7 8 = v885 z := by
  rw [Circuit.Affines.a885]
  norm_num [gradient]

theorem e7_9 (z : Root.Vector) : gradient (chartMap z) 7 9 = v885 z := by
  rw [Circuit.Affines.a885]
  norm_num [gradient]

theorem e7_10 (z : Root.Vector) : gradient (chartMap z) 7 10 = v885 z := by
  rw [Circuit.Affines.a885]
  norm_num [gradient]

theorem e7_11 (z : Root.Vector) : gradient (chartMap z) 7 11 = v885 z := by
  rw [Circuit.Affines.a885]
  norm_num [gradient]

theorem e7_12 (z : Root.Vector) : gradient (chartMap z) 7 12 = v885 z := by
  rw [Circuit.Affines.a885]
  norm_num [gradient]

theorem e7_13 (z : Root.Vector) : gradient (chartMap z) 7 13 = v895 z := by
  rw [Circuit.Affines.a895]
  norm_num [gradient]
  ring

theorem e7_14 (z : Root.Vector) : gradient (chartMap z) 7 14 = v885 z := by
  rw [Circuit.Affines.a885]
  norm_num [gradient]

theorem e7_15 (z : Root.Vector) : gradient (chartMap z) 7 15 = v885 z := by
  rw [Circuit.Affines.a885]
  norm_num [gradient]

theorem e7_16 (z : Root.Vector) : gradient (chartMap z) 7 16 = v885 z := by
  rw [Circuit.Affines.a885]
  norm_num [gradient]

theorem e7_17 (z : Root.Vector) : gradient (chartMap z) 7 17 = v885 z := by
  rw [Circuit.Affines.a885]
  norm_num [gradient]

theorem e7_18 (z : Root.Vector) : gradient (chartMap z) 7 18 = v885 z := by
  rw [Circuit.Affines.a885]
  norm_num [gradient]

theorem e7_19 (z : Root.Vector) : gradient (chartMap z) 7 19 = v885 z := by
  rw [Circuit.Affines.a885]
  norm_num [gradient]

theorem e7_20 (z : Root.Vector) : gradient (chartMap z) 7 20 = v896 z := by
  rw [Circuit.Affines.a896]
  norm_num [gradient]

theorem row7 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 7 j = ((![v885 z, v885 z, v885 z, v885 z, v885 z, v885 z, v888 z, v891 z, v885 z, v885 z, v885 z, v885 z, v885 z, v895 z, v885 z, v885 z, v885 z, v885 z, v885 z, v885 z, v896 z] : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e7_0 z
  · exact e7_1 z
  · exact e7_2 z
  · exact e7_3 z
  · exact e7_4 z
  · exact e7_5 z
  · exact e7_6 z
  · exact e7_7 z
  · exact e7_8 z
  · exact e7_9 z
  · exact e7_10 z
  · exact e7_11 z
  · exact e7_12 z
  · exact e7_13 z
  · exact e7_14 z
  · exact e7_15 z
  · exact e7_16 z
  · exact e7_17 z
  · exact e7_18 z
  · exact e7_19 z
  · exact e7_20 z

end DiskCovering.N27.Upper.StressChart.GradientRows
