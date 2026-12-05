module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.GradientRows

open Circuit
open scoped Matrix BigOperators

theorem e1_0 (z : Root.Vector) : gradient (chartMap z) 1 0 = v770 z := by
  rw [Circuit.Affines.a770]
  norm_num [gradient]

theorem e1_1 (z : Root.Vector) : gradient (chartMap z) 1 1 = v770 z := by
  rw [Circuit.Affines.a770]
  norm_num [gradient]

theorem e1_2 (z : Root.Vector) : gradient (chartMap z) 1 2 = v770 z := by
  rw [Circuit.Affines.a770]
  norm_num [gradient]

theorem e1_3 (z : Root.Vector) : gradient (chartMap z) 1 3 = v770 z := by
  rw [Circuit.Affines.a770]
  norm_num [gradient]

theorem e1_4 (z : Root.Vector) : gradient (chartMap z) 1 4 = v770 z := by
  rw [Circuit.Affines.a770]
  norm_num [gradient]

theorem e1_5 (z : Root.Vector) : gradient (chartMap z) 1 5 = v770 z := by
  rw [Circuit.Affines.a770]
  norm_num [gradient]

theorem e1_6 (z : Root.Vector) : gradient (chartMap z) 1 6 = v773 z := by
  rw [Circuit.Affines.a773]
  norm_num [gradient]
  ring

theorem e1_7 (z : Root.Vector) : gradient (chartMap z) 1 7 = v776 z := by
  rw [Circuit.Affines.a776]
  norm_num [gradient]
  ring

theorem e1_8 (z : Root.Vector) : gradient (chartMap z) 1 8 = v770 z := by
  rw [Circuit.Affines.a770]
  norm_num [gradient]

theorem e1_9 (z : Root.Vector) : gradient (chartMap z) 1 9 = v779 z := by
  rw [Circuit.Affines.a779]
  norm_num [gradient]
  ring

theorem e1_10 (z : Root.Vector) : gradient (chartMap z) 1 10 = v782 z := by
  rw [Circuit.Affines.a782]
  norm_num [gradient]
  ring

theorem e1_11 (z : Root.Vector) : gradient (chartMap z) 1 11 = v770 z := by
  rw [Circuit.Affines.a770]
  norm_num [gradient]

theorem e1_12 (z : Root.Vector) : gradient (chartMap z) 1 12 = v770 z := by
  rw [Circuit.Affines.a770]
  norm_num [gradient]

theorem e1_13 (z : Root.Vector) : gradient (chartMap z) 1 13 = v770 z := by
  rw [Circuit.Affines.a770]
  norm_num [gradient]

theorem e1_14 (z : Root.Vector) : gradient (chartMap z) 1 14 = v770 z := by
  rw [Circuit.Affines.a770]
  norm_num [gradient]

theorem e1_15 (z : Root.Vector) : gradient (chartMap z) 1 15 = v770 z := by
  rw [Circuit.Affines.a770]
  norm_num [gradient]

theorem e1_16 (z : Root.Vector) : gradient (chartMap z) 1 16 = v770 z := by
  rw [Circuit.Affines.a770]
  norm_num [gradient]

theorem e1_17 (z : Root.Vector) : gradient (chartMap z) 1 17 = v770 z := by
  rw [Circuit.Affines.a770]
  norm_num [gradient]

theorem e1_18 (z : Root.Vector) : gradient (chartMap z) 1 18 = v770 z := by
  rw [Circuit.Affines.a770]
  norm_num [gradient]

theorem e1_19 (z : Root.Vector) : gradient (chartMap z) 1 19 = v770 z := by
  rw [Circuit.Affines.a770]
  norm_num [gradient]

theorem e1_20 (z : Root.Vector) : gradient (chartMap z) 1 20 = v783 z := by
  rw [Circuit.Affines.a783]
  norm_num [gradient]

theorem row1 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 1 j = ((![v770 z, v770 z, v770 z, v770 z, v770 z, v770 z, v773 z, v776 z, v770 z, v779 z, v782 z, v770 z, v770 z, v770 z, v770 z, v770 z, v770 z, v770 z, v770 z, v770 z, v783 z] : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e1_0 z
  · exact e1_1 z
  · exact e1_2 z
  · exact e1_3 z
  · exact e1_4 z
  · exact e1_5 z
  · exact e1_6 z
  · exact e1_7 z
  · exact e1_8 z
  · exact e1_9 z
  · exact e1_10 z
  · exact e1_11 z
  · exact e1_12 z
  · exact e1_13 z
  · exact e1_14 z
  · exact e1_15 z
  · exact e1_16 z
  · exact e1_17 z
  · exact e1_18 z
  · exact e1_19 z
  · exact e1_20 z

end DiskCovering.N27.Upper.StressChart.GradientRows
