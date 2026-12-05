module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.StructuralRows

open Circuit
open scoped Matrix BigOperators

private theorem structural_row (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 7 j = gradient (chartMap z) 11 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e7_0 (z : Root.Vector) : structuralBlock z 7 0 = v1133 z := by
  rw [structural_row, Circuit.Affines.a1133]
  norm_num [eliminatedIndex, gradient]

theorem e7_1 (z : Root.Vector) : structuralBlock z 7 1 = v1133 z := by
  rw [structural_row, Circuit.Affines.a1133]
  norm_num [eliminatedIndex, gradient]

theorem e7_2 (z : Root.Vector) : structuralBlock z 7 2 = v1133 z := by
  rw [structural_row, Circuit.Affines.a1133]
  norm_num [eliminatedIndex, gradient]

theorem e7_3 (z : Root.Vector) : structuralBlock z 7 3 = v1133 z := by
  rw [structural_row, Circuit.Affines.a1133]
  norm_num [eliminatedIndex, gradient]

theorem e7_4 (z : Root.Vector) : structuralBlock z 7 4 = v1137 z := by
  rw [structural_row, Circuit.Affines.a1137]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e7_5 (z : Root.Vector) : structuralBlock z 7 5 = v1133 z := by
  rw [structural_row, Circuit.Affines.a1133]
  norm_num [eliminatedIndex, gradient]

theorem e7_6 (z : Root.Vector) : structuralBlock z 7 6 = v1133 z := by
  rw [structural_row, Circuit.Affines.a1133]
  norm_num [eliminatedIndex, gradient]

theorem e7_7 (z : Root.Vector) : structuralBlock z 7 7 = v1133 z := by
  rw [structural_row, Circuit.Affines.a1133]
  norm_num [eliminatedIndex, gradient]

theorem e7_8 (z : Root.Vector) : structuralBlock z 7 8 = v1133 z := by
  rw [structural_row, Circuit.Affines.a1133]
  norm_num [eliminatedIndex, gradient]

theorem e7_9 (z : Root.Vector) : structuralBlock z 7 9 = v1133 z := by
  rw [structural_row, Circuit.Affines.a1133]
  norm_num [eliminatedIndex, gradient]

theorem e7_10 (z : Root.Vector) : structuralBlock z 7 10 = v1133 z := by
  rw [structural_row, Circuit.Affines.a1133]
  norm_num [eliminatedIndex, gradient]

theorem e7_11 (z : Root.Vector) : structuralBlock z 7 11 = v1139 z := by
  rw [structural_row, Circuit.Affines.a1139]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e7_12 (z : Root.Vector) : structuralBlock z 7 12 = v1133 z := by
  rw [structural_row, Circuit.Affines.a1133]
  norm_num [eliminatedIndex, gradient]

theorem e7_13 (z : Root.Vector) : structuralBlock z 7 13 = v1133 z := by
  rw [structural_row, Circuit.Affines.a1133]
  norm_num [eliminatedIndex, gradient]

theorem e7_14 (z : Root.Vector) : structuralBlock z 7 14 = v1133 z := by
  rw [structural_row, Circuit.Affines.a1133]
  norm_num [eliminatedIndex, gradient]

theorem e7_15 (z : Root.Vector) : structuralBlock z 7 15 = v1133 z := by
  rw [structural_row, Circuit.Affines.a1133]
  norm_num [eliminatedIndex, gradient]

theorem row7 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 7 j = ((![v1133 z, v1133 z, v1133 z, v1133 z, v1137 z, v1133 z, v1133 z, v1133 z, v1133 z, v1133 z, v1133 z, v1139 z, v1133 z, v1133 z, v1133 z, v1133 z] : Fin 16 → ℝ) j) := by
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

end DiskCovering.N27.Upper.StressChart.StructuralRows
