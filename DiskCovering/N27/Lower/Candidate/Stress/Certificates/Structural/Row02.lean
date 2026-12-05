module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.StructuralRows

open Circuit
open scoped Matrix BigOperators

private theorem structural_row (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 2 j = gradient (chartMap z) 6 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e2_0 (z : Root.Vector) : structuralBlock z 2 0 = v1093 z := by
  rw [structural_row, Circuit.Affines.a1093]
  norm_num [eliminatedIndex, gradient]

theorem e2_1 (z : Root.Vector) : structuralBlock z 2 1 = v1093 z := by
  rw [structural_row, Circuit.Affines.a1093]
  norm_num [eliminatedIndex, gradient]

theorem e2_2 (z : Root.Vector) : structuralBlock z 2 2 = v1093 z := by
  rw [structural_row, Circuit.Affines.a1093]
  norm_num [eliminatedIndex, gradient]

theorem e2_3 (z : Root.Vector) : structuralBlock z 2 3 = v1095 z := by
  rw [structural_row, Circuit.Affines.a1095]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e2_4 (z : Root.Vector) : structuralBlock z 2 4 = v1093 z := by
  rw [structural_row, Circuit.Affines.a1093]
  norm_num [eliminatedIndex, gradient]

theorem e2_5 (z : Root.Vector) : structuralBlock z 2 5 = v1093 z := by
  rw [structural_row, Circuit.Affines.a1093]
  norm_num [eliminatedIndex, gradient]

theorem e2_6 (z : Root.Vector) : structuralBlock z 2 6 = v1093 z := by
  rw [structural_row, Circuit.Affines.a1093]
  norm_num [eliminatedIndex, gradient]

theorem e2_7 (z : Root.Vector) : structuralBlock z 2 7 = v1093 z := by
  rw [structural_row, Circuit.Affines.a1093]
  norm_num [eliminatedIndex, gradient]

theorem e2_8 (z : Root.Vector) : structuralBlock z 2 8 = v1093 z := by
  rw [structural_row, Circuit.Affines.a1093]
  norm_num [eliminatedIndex, gradient]

theorem e2_9 (z : Root.Vector) : structuralBlock z 2 9 = v1097 z := by
  rw [structural_row, Circuit.Affines.a1097]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e2_10 (z : Root.Vector) : structuralBlock z 2 10 = v1093 z := by
  rw [structural_row, Circuit.Affines.a1093]
  norm_num [eliminatedIndex, gradient]

theorem e2_11 (z : Root.Vector) : structuralBlock z 2 11 = v1093 z := by
  rw [structural_row, Circuit.Affines.a1093]
  norm_num [eliminatedIndex, gradient]

theorem e2_12 (z : Root.Vector) : structuralBlock z 2 12 = v1093 z := by
  rw [structural_row, Circuit.Affines.a1093]
  norm_num [eliminatedIndex, gradient]

theorem e2_13 (z : Root.Vector) : structuralBlock z 2 13 = v1093 z := by
  rw [structural_row, Circuit.Affines.a1093]
  norm_num [eliminatedIndex, gradient]

theorem e2_14 (z : Root.Vector) : structuralBlock z 2 14 = v1093 z := by
  rw [structural_row, Circuit.Affines.a1093]
  norm_num [eliminatedIndex, gradient]

theorem e2_15 (z : Root.Vector) : structuralBlock z 2 15 = v1093 z := by
  rw [structural_row, Circuit.Affines.a1093]
  norm_num [eliminatedIndex, gradient]

theorem row2 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 2 j = ((![v1093 z, v1093 z, v1093 z, v1095 z, v1093 z, v1093 z, v1093 z, v1093 z, v1093 z, v1097 z, v1093 z, v1093 z, v1093 z, v1093 z, v1093 z, v1093 z] : Fin 16 → ℝ) j) := by
  fin_cases j
  · exact e2_0 z
  · exact e2_1 z
  · exact e2_2 z
  · exact e2_3 z
  · exact e2_4 z
  · exact e2_5 z
  · exact e2_6 z
  · exact e2_7 z
  · exact e2_8 z
  · exact e2_9 z
  · exact e2_10 z
  · exact e2_11 z
  · exact e2_12 z
  · exact e2_13 z
  · exact e2_14 z
  · exact e2_15 z

end DiskCovering.N27.Upper.StressChart.StructuralRows
