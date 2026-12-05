module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.GradientRows

open Circuit
open scoped Matrix BigOperators

theorem e0_0 (z : Root.Vector) : gradient (chartMap z) 0 0 = v746 z := by
  rw [Circuit.Affines.a746]
  norm_num [gradient]
  ring

theorem e0_1 (z : Root.Vector) : gradient (chartMap z) 0 1 = v751 z := by
  rw [Circuit.Affines.a751]
  norm_num [gradient]
  ring

theorem e0_2 (z : Root.Vector) : gradient (chartMap z) 0 2 = v753 z := by
  rw [Circuit.Affines.a753]
  norm_num [gradient]

theorem e0_3 (z : Root.Vector) : gradient (chartMap z) 0 3 = v753 z := by
  rw [Circuit.Affines.a753]
  norm_num [gradient]

theorem e0_4 (z : Root.Vector) : gradient (chartMap z) 0 4 = v753 z := by
  rw [Circuit.Affines.a753]
  norm_num [gradient]

theorem e0_5 (z : Root.Vector) : gradient (chartMap z) 0 5 = v753 z := by
  rw [Circuit.Affines.a753]
  norm_num [gradient]

theorem e0_6 (z : Root.Vector) : gradient (chartMap z) 0 6 = v753 z := by
  rw [Circuit.Affines.a753]
  norm_num [gradient]

theorem e0_7 (z : Root.Vector) : gradient (chartMap z) 0 7 = v753 z := by
  rw [Circuit.Affines.a753]
  norm_num [gradient]

theorem e0_8 (z : Root.Vector) : gradient (chartMap z) 0 8 = v753 z := by
  rw [Circuit.Affines.a753]
  norm_num [gradient]

theorem e0_9 (z : Root.Vector) : gradient (chartMap z) 0 9 = v756 z := by
  rw [Circuit.Affines.a756]
  norm_num [gradient]
  ring

theorem e0_10 (z : Root.Vector) : gradient (chartMap z) 0 10 = v760 z := by
  rw [Circuit.Affines.a760]
  norm_num [gradient]
  ring

theorem e0_11 (z : Root.Vector) : gradient (chartMap z) 0 11 = v753 z := by
  rw [Circuit.Affines.a753]
  norm_num [gradient]

theorem e0_12 (z : Root.Vector) : gradient (chartMap z) 0 12 = v753 z := by
  rw [Circuit.Affines.a753]
  norm_num [gradient]

theorem e0_13 (z : Root.Vector) : gradient (chartMap z) 0 13 = v753 z := by
  rw [Circuit.Affines.a753]
  norm_num [gradient]

theorem e0_14 (z : Root.Vector) : gradient (chartMap z) 0 14 = v753 z := by
  rw [Circuit.Affines.a753]
  norm_num [gradient]

theorem e0_15 (z : Root.Vector) : gradient (chartMap z) 0 15 = v753 z := by
  rw [Circuit.Affines.a753]
  norm_num [gradient]

theorem e0_16 (z : Root.Vector) : gradient (chartMap z) 0 16 = v753 z := by
  rw [Circuit.Affines.a753]
  norm_num [gradient]

theorem e0_17 (z : Root.Vector) : gradient (chartMap z) 0 17 = v753 z := by
  rw [Circuit.Affines.a753]
  norm_num [gradient]

theorem e0_18 (z : Root.Vector) : gradient (chartMap z) 0 18 = v753 z := by
  rw [Circuit.Affines.a753]
  norm_num [gradient]

theorem e0_19 (z : Root.Vector) : gradient (chartMap z) 0 19 = v753 z := by
  rw [Circuit.Affines.a753]
  norm_num [gradient]

theorem e0_20 (z : Root.Vector) : gradient (chartMap z) 0 20 = v762 z := by
  rw [Circuit.Affines.a762]
  norm_num [gradient]

theorem row0 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 0 j = ((![v746 z, v751 z, v753 z, v753 z, v753 z, v753 z, v753 z, v753 z, v753 z, v756 z, v760 z, v753 z, v753 z, v753 z, v753 z, v753 z, v753 z, v753 z, v753 z, v753 z, v762 z] : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e0_0 z
  · exact e0_1 z
  · exact e0_2 z
  · exact e0_3 z
  · exact e0_4 z
  · exact e0_5 z
  · exact e0_6 z
  · exact e0_7 z
  · exact e0_8 z
  · exact e0_9 z
  · exact e0_10 z
  · exact e0_11 z
  · exact e0_12 z
  · exact e0_13 z
  · exact e0_14 z
  · exact e0_15 z
  · exact e0_16 z
  · exact e0_17 z
  · exact e0_18 z
  · exact e0_19 z
  · exact e0_20 z

end DiskCovering.N27.Upper.StressChart.GradientRows
