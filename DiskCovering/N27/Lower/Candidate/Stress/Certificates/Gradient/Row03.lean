module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.GradientRows

open Circuit
open scoped Matrix BigOperators

theorem e3_0 (z : Root.Vector) : gradient (chartMap z) 3 0 = v811 z := by
  rw [Circuit.Affines.a811]
  norm_num [gradient]
  ring

theorem e3_1 (z : Root.Vector) : gradient (chartMap z) 3 1 = v815 z := by
  rw [Circuit.Affines.a815]
  norm_num [gradient]
  ring

theorem e3_2 (z : Root.Vector) : gradient (chartMap z) 3 2 = v817 z := by
  rw [Circuit.Affines.a817]
  norm_num [gradient]

theorem e3_3 (z : Root.Vector) : gradient (chartMap z) 3 3 = v817 z := by
  rw [Circuit.Affines.a817]
  norm_num [gradient]

theorem e3_4 (z : Root.Vector) : gradient (chartMap z) 3 4 = v817 z := by
  rw [Circuit.Affines.a817]
  norm_num [gradient]

theorem e3_5 (z : Root.Vector) : gradient (chartMap z) 3 5 = v817 z := by
  rw [Circuit.Affines.a817]
  norm_num [gradient]

theorem e3_6 (z : Root.Vector) : gradient (chartMap z) 3 6 = v817 z := by
  rw [Circuit.Affines.a817]
  norm_num [gradient]

theorem e3_7 (z : Root.Vector) : gradient (chartMap z) 3 7 = v817 z := by
  rw [Circuit.Affines.a817]
  norm_num [gradient]

theorem e3_8 (z : Root.Vector) : gradient (chartMap z) 3 8 = v817 z := by
  rw [Circuit.Affines.a817]
  norm_num [gradient]

theorem e3_9 (z : Root.Vector) : gradient (chartMap z) 3 9 = v817 z := by
  rw [Circuit.Affines.a817]
  norm_num [gradient]

theorem e3_10 (z : Root.Vector) : gradient (chartMap z) 3 10 = v817 z := by
  rw [Circuit.Affines.a817]
  norm_num [gradient]

theorem e3_11 (z : Root.Vector) : gradient (chartMap z) 3 11 = v820 z := by
  rw [Circuit.Affines.a820]
  norm_num [gradient]
  ring

theorem e3_12 (z : Root.Vector) : gradient (chartMap z) 3 12 = v823 z := by
  rw [Circuit.Affines.a823]
  norm_num [gradient]
  ring

theorem e3_13 (z : Root.Vector) : gradient (chartMap z) 3 13 = v817 z := by
  rw [Circuit.Affines.a817]
  norm_num [gradient]

theorem e3_14 (z : Root.Vector) : gradient (chartMap z) 3 14 = v817 z := by
  rw [Circuit.Affines.a817]
  norm_num [gradient]

theorem e3_15 (z : Root.Vector) : gradient (chartMap z) 3 15 = v817 z := by
  rw [Circuit.Affines.a817]
  norm_num [gradient]

theorem e3_16 (z : Root.Vector) : gradient (chartMap z) 3 16 = v817 z := by
  rw [Circuit.Affines.a817]
  norm_num [gradient]

theorem e3_17 (z : Root.Vector) : gradient (chartMap z) 3 17 = v817 z := by
  rw [Circuit.Affines.a817]
  norm_num [gradient]

theorem e3_18 (z : Root.Vector) : gradient (chartMap z) 3 18 = v817 z := by
  rw [Circuit.Affines.a817]
  norm_num [gradient]

theorem e3_19 (z : Root.Vector) : gradient (chartMap z) 3 19 = v817 z := by
  rw [Circuit.Affines.a817]
  norm_num [gradient]

theorem e3_20 (z : Root.Vector) : gradient (chartMap z) 3 20 = v824 z := by
  rw [Circuit.Affines.a824]
  norm_num [gradient]

theorem row3 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 3 j = ((![v811 z, v815 z, v817 z, v817 z, v817 z, v817 z, v817 z, v817 z, v817 z, v817 z, v817 z, v820 z, v823 z, v817 z, v817 z, v817 z, v817 z, v817 z, v817 z, v817 z, v824 z] : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e3_0 z
  · exact e3_1 z
  · exact e3_2 z
  · exact e3_3 z
  · exact e3_4 z
  · exact e3_5 z
  · exact e3_6 z
  · exact e3_7 z
  · exact e3_8 z
  · exact e3_9 z
  · exact e3_10 z
  · exact e3_11 z
  · exact e3_12 z
  · exact e3_13 z
  · exact e3_14 z
  · exact e3_15 z
  · exact e3_16 z
  · exact e3_17 z
  · exact e3_18 z
  · exact e3_19 z
  · exact e3_20 z

end DiskCovering.N27.Upper.StressChart.GradientRows
