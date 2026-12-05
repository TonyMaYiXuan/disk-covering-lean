module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.StructuralRows

open Circuit
open scoped Matrix BigOperators

private theorem structural_row (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 9 j = gradient (chartMap z) 13 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e9_0 (z : Root.Vector) : structuralBlock z 9 0 = v1151 z := by
  rw [structural_row, Circuit.Affines.a1151]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e9_1 (z : Root.Vector) : structuralBlock z 9 1 = v1155 z := by
  rw [structural_row, Circuit.Affines.a1155]
  norm_num [eliminatedIndex, gradient]

theorem e9_2 (z : Root.Vector) : structuralBlock z 9 2 = v1155 z := by
  rw [structural_row, Circuit.Affines.a1155]
  norm_num [eliminatedIndex, gradient]

theorem e9_3 (z : Root.Vector) : structuralBlock z 9 3 = v1155 z := by
  rw [structural_row, Circuit.Affines.a1155]
  norm_num [eliminatedIndex, gradient]

theorem e9_4 (z : Root.Vector) : structuralBlock z 9 4 = v1155 z := by
  rw [structural_row, Circuit.Affines.a1155]
  norm_num [eliminatedIndex, gradient]

theorem e9_5 (z : Root.Vector) : structuralBlock z 9 5 = v1155 z := by
  rw [structural_row, Circuit.Affines.a1155]
  norm_num [eliminatedIndex, gradient]

theorem e9_6 (z : Root.Vector) : structuralBlock z 9 6 = v1155 z := by
  rw [structural_row, Circuit.Affines.a1155]
  norm_num [eliminatedIndex, gradient]

theorem e9_7 (z : Root.Vector) : structuralBlock z 9 7 = v1155 z := by
  rw [structural_row, Circuit.Affines.a1155]
  norm_num [eliminatedIndex, gradient]

theorem e9_8 (z : Root.Vector) : structuralBlock z 9 8 = v1155 z := by
  rw [structural_row, Circuit.Affines.a1155]
  norm_num [eliminatedIndex, gradient]

theorem e9_9 (z : Root.Vector) : structuralBlock z 9 9 = v1155 z := by
  rw [structural_row, Circuit.Affines.a1155]
  norm_num [eliminatedIndex, gradient]

theorem e9_10 (z : Root.Vector) : structuralBlock z 9 10 = v1155 z := by
  rw [structural_row, Circuit.Affines.a1155]
  norm_num [eliminatedIndex, gradient]

theorem e9_11 (z : Root.Vector) : structuralBlock z 9 11 = v1155 z := by
  rw [structural_row, Circuit.Affines.a1155]
  norm_num [eliminatedIndex, gradient]

theorem e9_12 (z : Root.Vector) : structuralBlock z 9 12 = v1157 z := by
  rw [structural_row, Circuit.Affines.a1157]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e9_13 (z : Root.Vector) : structuralBlock z 9 13 = v1159 z := by
  rw [structural_row, Circuit.Affines.a1159]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e9_14 (z : Root.Vector) : structuralBlock z 9 14 = v1155 z := by
  rw [structural_row, Circuit.Affines.a1155]
  norm_num [eliminatedIndex, gradient]

theorem e9_15 (z : Root.Vector) : structuralBlock z 9 15 = v1155 z := by
  rw [structural_row, Circuit.Affines.a1155]
  norm_num [eliminatedIndex, gradient]

theorem row9 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 9 j = ((![v1151 z, v1155 z, v1155 z, v1155 z, v1155 z, v1155 z, v1155 z, v1155 z, v1155 z, v1155 z, v1155 z, v1155 z, v1157 z, v1159 z, v1155 z, v1155 z] : Fin 16 → ℝ) j) := by
  fin_cases j
  · exact e9_0 z
  · exact e9_1 z
  · exact e9_2 z
  · exact e9_3 z
  · exact e9_4 z
  · exact e9_5 z
  · exact e9_6 z
  · exact e9_7 z
  · exact e9_8 z
  · exact e9_9 z
  · exact e9_10 z
  · exact e9_11 z
  · exact e9_12 z
  · exact e9_13 z
  · exact e9_14 z
  · exact e9_15 z

end DiskCovering.N27.Upper.StressChart.StructuralRows
