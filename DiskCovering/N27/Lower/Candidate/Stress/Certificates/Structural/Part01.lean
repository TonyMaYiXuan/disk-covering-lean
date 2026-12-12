module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Part01
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Upper.StressChart.StructuralRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap eliminatedIndex gradient structuralBlock structuralMatrix)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

private theorem structural_row_08 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 8 j = gradient (chartMap z) 12 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e8_0 (z : Root.Vector) : structuralBlock z 8 0 = v1143 z := by
  rw [structural_row_08, Affines.Upper.StressChart.Circuit.a1143]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e8_1 (z : Root.Vector) : structuralBlock z 8 1 = v1147 z := by
  rw [structural_row_08, Affines.Upper.StressChart.Circuit.a1147]
  norm_num [eliminatedIndex, gradient]

theorem e8_2 (z : Root.Vector) : structuralBlock z 8 2 = v1147 z := by
  rw [structural_row_08, Affines.Upper.StressChart.Circuit.a1147]
  norm_num [eliminatedIndex, gradient]

theorem e8_3 (z : Root.Vector) : structuralBlock z 8 3 = v1147 z := by
  rw [structural_row_08, Affines.Upper.StressChart.Circuit.a1147]
  norm_num [eliminatedIndex, gradient]

theorem e8_4 (z : Root.Vector) : structuralBlock z 8 4 = v1147 z := by
  rw [structural_row_08, Affines.Upper.StressChart.Circuit.a1147]
  norm_num [eliminatedIndex, gradient]

theorem e8_5 (z : Root.Vector) : structuralBlock z 8 5 = v1147 z := by
  rw [structural_row_08, Affines.Upper.StressChart.Circuit.a1147]
  norm_num [eliminatedIndex, gradient]

theorem e8_6 (z : Root.Vector) : structuralBlock z 8 6 = v1147 z := by
  rw [structural_row_08, Affines.Upper.StressChart.Circuit.a1147]
  norm_num [eliminatedIndex, gradient]

theorem e8_7 (z : Root.Vector) : structuralBlock z 8 7 = v1147 z := by
  rw [structural_row_08, Affines.Upper.StressChart.Circuit.a1147]
  norm_num [eliminatedIndex, gradient]

theorem e8_8 (z : Root.Vector) : structuralBlock z 8 8 = v1147 z := by
  rw [structural_row_08, Affines.Upper.StressChart.Circuit.a1147]
  norm_num [eliminatedIndex, gradient]

theorem e8_9 (z : Root.Vector) : structuralBlock z 8 9 = v1147 z := by
  rw [structural_row_08, Affines.Upper.StressChart.Circuit.a1147]
  norm_num [eliminatedIndex, gradient]

theorem e8_10 (z : Root.Vector) : structuralBlock z 8 10 = v1147 z := by
  rw [structural_row_08, Affines.Upper.StressChart.Circuit.a1147]
  norm_num [eliminatedIndex, gradient]

theorem e8_11 (z : Root.Vector) : structuralBlock z 8 11 = v1147 z := by
  rw [structural_row_08, Affines.Upper.StressChart.Circuit.a1147]
  norm_num [eliminatedIndex, gradient]

theorem e8_12 (z : Root.Vector) : structuralBlock z 8 12 = v1147 z := by
  rw [structural_row_08, Affines.Upper.StressChart.Circuit.a1147]
  norm_num [eliminatedIndex, gradient]

theorem e8_13 (z : Root.Vector) : structuralBlock z 8 13 = v1147 z := by
  rw [structural_row_08, Affines.Upper.StressChart.Circuit.a1147]
  norm_num [eliminatedIndex, gradient]

theorem e8_14 (z : Root.Vector) : structuralBlock z 8 14 = v1147 z := by
  rw [structural_row_08, Affines.Upper.StressChart.Circuit.a1147]
  norm_num [eliminatedIndex, gradient]

theorem e8_15 (z : Root.Vector) : structuralBlock z 8 15 = v1147 z := by
  rw [structural_row_08, Affines.Upper.StressChart.Circuit.a1147]
  norm_num [eliminatedIndex, gradient]

theorem row8 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 8 j = (((Matrix.vecCons (v1143 z) (Matrix.vecCons (v1147 z) (Matrix.vecCons (v1147 z) (Matrix.vecCons (v1147 z) (Matrix.vecCons (v1147 z) (Matrix.vecCons (v1147 z) (Matrix.vecCons (v1147 z) (Matrix.vecCons (v1147 z) (Matrix.vecCons (v1147 z) (Matrix.vecCons (v1147 z) (Matrix.vecCons (v1147 z) (Matrix.vecCons (v1147 z) (Matrix.vecCons (v1147 z) (Matrix.vecCons (v1147 z) (Matrix.vecCons (v1147 z) (Matrix.vecCons (v1147 z) Matrix.vecEmpty)))))))))))))))) : Fin 16 → ℝ) j) := by
  fin_cases j
  · exact e8_0 z
  · exact e8_1 z
  · exact e8_2 z
  · exact e8_3 z
  · exact e8_4 z
  · exact e8_5 z
  · exact e8_6 z
  · exact e8_7 z
  · exact e8_8 z
  · exact e8_9 z
  · exact e8_10 z
  · exact e8_11 z
  · exact e8_12 z
  · exact e8_13 z
  · exact e8_14 z
  · exact e8_15 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Upper.StressChart.StructuralRows
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Upper.StressChart.StructuralRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap eliminatedIndex gradient structuralBlock structuralMatrix)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

private theorem structural_row_09 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 9 j = gradient (chartMap z) 13 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e9_0 (z : Root.Vector) : structuralBlock z 9 0 = v1151 z := by
  rw [structural_row_09, Affines.Upper.StressChart.Circuit.a1151]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e9_1 (z : Root.Vector) : structuralBlock z 9 1 = v1155 z := by
  rw [structural_row_09, Affines.Upper.StressChart.Circuit.a1155]
  norm_num [eliminatedIndex, gradient]

theorem e9_2 (z : Root.Vector) : structuralBlock z 9 2 = v1155 z := by
  rw [structural_row_09, Affines.Upper.StressChart.Circuit.a1155]
  norm_num [eliminatedIndex, gradient]

theorem e9_3 (z : Root.Vector) : structuralBlock z 9 3 = v1155 z := by
  rw [structural_row_09, Affines.Upper.StressChart.Circuit.a1155]
  norm_num [eliminatedIndex, gradient]

theorem e9_4 (z : Root.Vector) : structuralBlock z 9 4 = v1155 z := by
  rw [structural_row_09, Affines.Upper.StressChart.Circuit.a1155]
  norm_num [eliminatedIndex, gradient]

theorem e9_5 (z : Root.Vector) : structuralBlock z 9 5 = v1155 z := by
  rw [structural_row_09, Affines.Upper.StressChart.Circuit.a1155]
  norm_num [eliminatedIndex, gradient]

theorem e9_6 (z : Root.Vector) : structuralBlock z 9 6 = v1155 z := by
  rw [structural_row_09, Affines.Upper.StressChart.Circuit.a1155]
  norm_num [eliminatedIndex, gradient]

theorem e9_7 (z : Root.Vector) : structuralBlock z 9 7 = v1155 z := by
  rw [structural_row_09, Affines.Upper.StressChart.Circuit.a1155]
  norm_num [eliminatedIndex, gradient]

theorem e9_8 (z : Root.Vector) : structuralBlock z 9 8 = v1155 z := by
  rw [structural_row_09, Affines.Upper.StressChart.Circuit.a1155]
  norm_num [eliminatedIndex, gradient]

theorem e9_9 (z : Root.Vector) : structuralBlock z 9 9 = v1155 z := by
  rw [structural_row_09, Affines.Upper.StressChart.Circuit.a1155]
  norm_num [eliminatedIndex, gradient]

theorem e9_10 (z : Root.Vector) : structuralBlock z 9 10 = v1155 z := by
  rw [structural_row_09, Affines.Upper.StressChart.Circuit.a1155]
  norm_num [eliminatedIndex, gradient]

theorem e9_11 (z : Root.Vector) : structuralBlock z 9 11 = v1155 z := by
  rw [structural_row_09, Affines.Upper.StressChart.Circuit.a1155]
  norm_num [eliminatedIndex, gradient]

theorem e9_12 (z : Root.Vector) : structuralBlock z 9 12 = v1157 z := by
  rw [structural_row_09, Affines.Upper.StressChart.Circuit.a1157]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e9_13 (z : Root.Vector) : structuralBlock z 9 13 = v1159 z := by
  rw [structural_row_09, Affines.Upper.StressChart.Circuit.a1159]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e9_14 (z : Root.Vector) : structuralBlock z 9 14 = v1155 z := by
  rw [structural_row_09, Affines.Upper.StressChart.Circuit.a1155]
  norm_num [eliminatedIndex, gradient]

theorem e9_15 (z : Root.Vector) : structuralBlock z 9 15 = v1155 z := by
  rw [structural_row_09, Affines.Upper.StressChart.Circuit.a1155]
  norm_num [eliminatedIndex, gradient]

theorem row9 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 9 j = (((Matrix.vecCons (v1151 z) (Matrix.vecCons (v1155 z) (Matrix.vecCons (v1155 z) (Matrix.vecCons (v1155 z) (Matrix.vecCons (v1155 z) (Matrix.vecCons (v1155 z) (Matrix.vecCons (v1155 z) (Matrix.vecCons (v1155 z) (Matrix.vecCons (v1155 z) (Matrix.vecCons (v1155 z) (Matrix.vecCons (v1155 z) (Matrix.vecCons (v1155 z) (Matrix.vecCons (v1157 z) (Matrix.vecCons (v1159 z) (Matrix.vecCons (v1155 z) (Matrix.vecCons (v1155 z) Matrix.vecEmpty)))))))))))))))) : Fin 16 → ℝ) j) := by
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

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Upper.StressChart.StructuralRows
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Upper.StressChart.StructuralRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap eliminatedIndex gradient structuralBlock structuralMatrix)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

private theorem structural_row_10 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 10 j = gradient (chartMap z) 17 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e10_0 (z : Root.Vector) : structuralBlock z 10 0 = v1163 z := by
  rw [structural_row_10, Affines.Upper.StressChart.Circuit.a1163]
  norm_num [eliminatedIndex, gradient]

theorem e10_1 (z : Root.Vector) : structuralBlock z 10 1 = v1163 z := by
  rw [structural_row_10, Affines.Upper.StressChart.Circuit.a1163]
  norm_num [eliminatedIndex, gradient]

theorem e10_2 (z : Root.Vector) : structuralBlock z 10 2 = v1163 z := by
  rw [structural_row_10, Affines.Upper.StressChart.Circuit.a1163]
  norm_num [eliminatedIndex, gradient]

theorem e10_3 (z : Root.Vector) : structuralBlock z 10 3 = v1163 z := by
  rw [structural_row_10, Affines.Upper.StressChart.Circuit.a1163]
  norm_num [eliminatedIndex, gradient]

theorem e10_4 (z : Root.Vector) : structuralBlock z 10 4 = v1163 z := by
  rw [structural_row_10, Affines.Upper.StressChart.Circuit.a1163]
  norm_num [eliminatedIndex, gradient]

theorem e10_5 (z : Root.Vector) : structuralBlock z 10 5 = v1163 z := by
  rw [structural_row_10, Affines.Upper.StressChart.Circuit.a1163]
  norm_num [eliminatedIndex, gradient]

theorem e10_6 (z : Root.Vector) : structuralBlock z 10 6 = v1163 z := by
  rw [structural_row_10, Affines.Upper.StressChart.Circuit.a1163]
  norm_num [eliminatedIndex, gradient]

theorem e10_7 (z : Root.Vector) : structuralBlock z 10 7 = v1163 z := by
  rw [structural_row_10, Affines.Upper.StressChart.Circuit.a1163]
  norm_num [eliminatedIndex, gradient]

theorem e10_8 (z : Root.Vector) : structuralBlock z 10 8 = v1163 z := by
  rw [structural_row_10, Affines.Upper.StressChart.Circuit.a1163]
  norm_num [eliminatedIndex, gradient]

theorem e10_9 (z : Root.Vector) : structuralBlock z 10 9 = v1163 z := by
  rw [structural_row_10, Affines.Upper.StressChart.Circuit.a1163]
  norm_num [eliminatedIndex, gradient]

theorem e10_10 (z : Root.Vector) : structuralBlock z 10 10 = v1163 z := by
  rw [structural_row_10, Affines.Upper.StressChart.Circuit.a1163]
  norm_num [eliminatedIndex, gradient]

theorem e10_11 (z : Root.Vector) : structuralBlock z 10 11 = v1163 z := by
  rw [structural_row_10, Affines.Upper.StressChart.Circuit.a1163]
  norm_num [eliminatedIndex, gradient]

theorem e10_12 (z : Root.Vector) : structuralBlock z 10 12 = v1165 z := by
  rw [structural_row_10, Affines.Upper.StressChart.Circuit.a1165]
  norm_num [eliminatedIndex, gradient]

theorem e10_13 (z : Root.Vector) : structuralBlock z 10 13 = v1167 z := by
  rw [structural_row_10, Affines.Upper.StressChart.Circuit.a1167]
  norm_num [eliminatedIndex, gradient]

theorem e10_14 (z : Root.Vector) : structuralBlock z 10 14 = v1163 z := by
  rw [structural_row_10, Affines.Upper.StressChart.Circuit.a1163]
  norm_num [eliminatedIndex, gradient]

theorem e10_15 (z : Root.Vector) : structuralBlock z 10 15 = v1163 z := by
  rw [structural_row_10, Affines.Upper.StressChart.Circuit.a1163]
  norm_num [eliminatedIndex, gradient]

theorem row10 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 10 j = (((Matrix.vecCons (v1163 z) (Matrix.vecCons (v1163 z) (Matrix.vecCons (v1163 z) (Matrix.vecCons (v1163 z) (Matrix.vecCons (v1163 z) (Matrix.vecCons (v1163 z) (Matrix.vecCons (v1163 z) (Matrix.vecCons (v1163 z) (Matrix.vecCons (v1163 z) (Matrix.vecCons (v1163 z) (Matrix.vecCons (v1163 z) (Matrix.vecCons (v1163 z) (Matrix.vecCons (v1165 z) (Matrix.vecCons (v1167 z) (Matrix.vecCons (v1163 z) (Matrix.vecCons (v1163 z) Matrix.vecEmpty)))))))))))))))) : Fin 16 → ℝ) j) := by
  fin_cases j
  · exact e10_0 z
  · exact e10_1 z
  · exact e10_2 z
  · exact e10_3 z
  · exact e10_4 z
  · exact e10_5 z
  · exact e10_6 z
  · exact e10_7 z
  · exact e10_8 z
  · exact e10_9 z
  · exact e10_10 z
  · exact e10_11 z
  · exact e10_12 z
  · exact e10_13 z
  · exact e10_14 z
  · exact e10_15 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Upper.StressChart.StructuralRows
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Upper.StressChart.StructuralRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap eliminatedIndex gradient structuralBlock structuralMatrix)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

private theorem structural_row_11 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 11 j = gradient (chartMap z) 18 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e11_0 (z : Root.Vector) : structuralBlock z 11 0 = v1169 z := by
  rw [structural_row_11, Affines.Upper.StressChart.Circuit.a1169]
  norm_num [eliminatedIndex, gradient]

theorem e11_1 (z : Root.Vector) : structuralBlock z 11 1 = v1169 z := by
  rw [structural_row_11, Affines.Upper.StressChart.Circuit.a1169]
  norm_num [eliminatedIndex, gradient]

theorem e11_2 (z : Root.Vector) : structuralBlock z 11 2 = v1169 z := by
  rw [structural_row_11, Affines.Upper.StressChart.Circuit.a1169]
  norm_num [eliminatedIndex, gradient]

theorem e11_3 (z : Root.Vector) : structuralBlock z 11 3 = v1169 z := by
  rw [structural_row_11, Affines.Upper.StressChart.Circuit.a1169]
  norm_num [eliminatedIndex, gradient]

theorem e11_4 (z : Root.Vector) : structuralBlock z 11 4 = v1169 z := by
  rw [structural_row_11, Affines.Upper.StressChart.Circuit.a1169]
  norm_num [eliminatedIndex, gradient]

theorem e11_5 (z : Root.Vector) : structuralBlock z 11 5 = v1169 z := by
  rw [structural_row_11, Affines.Upper.StressChart.Circuit.a1169]
  norm_num [eliminatedIndex, gradient]

theorem e11_6 (z : Root.Vector) : structuralBlock z 11 6 = v1169 z := by
  rw [structural_row_11, Affines.Upper.StressChart.Circuit.a1169]
  norm_num [eliminatedIndex, gradient]

theorem e11_7 (z : Root.Vector) : structuralBlock z 11 7 = v1169 z := by
  rw [structural_row_11, Affines.Upper.StressChart.Circuit.a1169]
  norm_num [eliminatedIndex, gradient]

theorem e11_8 (z : Root.Vector) : structuralBlock z 11 8 = v1169 z := by
  rw [structural_row_11, Affines.Upper.StressChart.Circuit.a1169]
  norm_num [eliminatedIndex, gradient]

theorem e11_9 (z : Root.Vector) : structuralBlock z 11 9 = v1169 z := by
  rw [structural_row_11, Affines.Upper.StressChart.Circuit.a1169]
  norm_num [eliminatedIndex, gradient]

theorem e11_10 (z : Root.Vector) : structuralBlock z 11 10 = v1169 z := by
  rw [structural_row_11, Affines.Upper.StressChart.Circuit.a1169]
  norm_num [eliminatedIndex, gradient]

theorem e11_11 (z : Root.Vector) : structuralBlock z 11 11 = v1169 z := by
  rw [structural_row_11, Affines.Upper.StressChart.Circuit.a1169]
  norm_num [eliminatedIndex, gradient]

theorem e11_12 (z : Root.Vector) : structuralBlock z 11 12 = v1169 z := by
  rw [structural_row_11, Affines.Upper.StressChart.Circuit.a1169]
  norm_num [eliminatedIndex, gradient]

theorem e11_13 (z : Root.Vector) : structuralBlock z 11 13 = v1169 z := by
  rw [structural_row_11, Affines.Upper.StressChart.Circuit.a1169]
  norm_num [eliminatedIndex, gradient]

theorem e11_14 (z : Root.Vector) : structuralBlock z 11 14 = v1171 z := by
  rw [structural_row_11, Affines.Upper.StressChart.Circuit.a1171]
  norm_num [eliminatedIndex, gradient]

theorem e11_15 (z : Root.Vector) : structuralBlock z 11 15 = v1173 z := by
  rw [structural_row_11, Affines.Upper.StressChart.Circuit.a1173]
  norm_num [eliminatedIndex, gradient]

theorem row11 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 11 j = (((Matrix.vecCons (v1169 z) (Matrix.vecCons (v1169 z) (Matrix.vecCons (v1169 z) (Matrix.vecCons (v1169 z) (Matrix.vecCons (v1169 z) (Matrix.vecCons (v1169 z) (Matrix.vecCons (v1169 z) (Matrix.vecCons (v1169 z) (Matrix.vecCons (v1169 z) (Matrix.vecCons (v1169 z) (Matrix.vecCons (v1169 z) (Matrix.vecCons (v1169 z) (Matrix.vecCons (v1169 z) (Matrix.vecCons (v1169 z) (Matrix.vecCons (v1171 z) (Matrix.vecCons (v1173 z) Matrix.vecEmpty)))))))))))))))) : Fin 16 → ℝ) j) := by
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

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Upper.StressChart.StructuralRows
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Upper.StressChart.StructuralRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap eliminatedIndex gradient structuralBlock structuralMatrix)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

private theorem structural_row_12 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 12 j = -gradient (chartMap z) 1 (eliminatedIndex j) + gradient (chartMap z) 3 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e12_0 (z : Root.Vector) : structuralBlock z 12 0 = v1177 z := by
  rw [structural_row_12, Affines.Upper.StressChart.Circuit.a1177]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e12_1 (z : Root.Vector) : structuralBlock z 12 1 = v1183 z := by
  rw [structural_row_12, Affines.Upper.StressChart.Circuit.a1183]
  norm_num [eliminatedIndex, gradient]

theorem e12_2 (z : Root.Vector) : structuralBlock z 12 2 = v1183 z := by
  rw [structural_row_12, Affines.Upper.StressChart.Circuit.a1183]
  norm_num [eliminatedIndex, gradient]

theorem e12_3 (z : Root.Vector) : structuralBlock z 12 3 = v1183 z := by
  rw [structural_row_12, Affines.Upper.StressChart.Circuit.a1183]
  norm_num [eliminatedIndex, gradient]

theorem e12_4 (z : Root.Vector) : structuralBlock z 12 4 = v1187 z := by
  rw [structural_row_12, Affines.Upper.StressChart.Circuit.a1187]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e12_5 (z : Root.Vector) : structuralBlock z 12 5 = v1183 z := by
  rw [structural_row_12, Affines.Upper.StressChart.Circuit.a1183]
  norm_num [eliminatedIndex, gradient]

theorem e12_6 (z : Root.Vector) : structuralBlock z 12 6 = v1189 z := by
  rw [structural_row_12, Affines.Upper.StressChart.Circuit.a1189]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e12_7 (z : Root.Vector) : structuralBlock z 12 7 = v1191 z := by
  rw [structural_row_12, Affines.Upper.StressChart.Circuit.a1191]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e12_8 (z : Root.Vector) : structuralBlock z 12 8 = v1194 z := by
  rw [structural_row_12, Affines.Upper.StressChart.Circuit.a1194]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e12_9 (z : Root.Vector) : structuralBlock z 12 9 = v1183 z := by
  rw [structural_row_12, Affines.Upper.StressChart.Circuit.a1183]
  norm_num [eliminatedIndex, gradient]

theorem e12_10 (z : Root.Vector) : structuralBlock z 12 10 = v1183 z := by
  rw [structural_row_12, Affines.Upper.StressChart.Circuit.a1183]
  norm_num [eliminatedIndex, gradient]

theorem e12_11 (z : Root.Vector) : structuralBlock z 12 11 = v1183 z := by
  rw [structural_row_12, Affines.Upper.StressChart.Circuit.a1183]
  norm_num [eliminatedIndex, gradient]

theorem e12_12 (z : Root.Vector) : structuralBlock z 12 12 = v1183 z := by
  rw [structural_row_12, Affines.Upper.StressChart.Circuit.a1183]
  norm_num [eliminatedIndex, gradient]

theorem e12_13 (z : Root.Vector) : structuralBlock z 12 13 = v1183 z := by
  rw [structural_row_12, Affines.Upper.StressChart.Circuit.a1183]
  norm_num [eliminatedIndex, gradient]

theorem e12_14 (z : Root.Vector) : structuralBlock z 12 14 = v1183 z := by
  rw [structural_row_12, Affines.Upper.StressChart.Circuit.a1183]
  norm_num [eliminatedIndex, gradient]

theorem e12_15 (z : Root.Vector) : structuralBlock z 12 15 = v1183 z := by
  rw [structural_row_12, Affines.Upper.StressChart.Circuit.a1183]
  norm_num [eliminatedIndex, gradient]

theorem row12 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 12 j = (((Matrix.vecCons (v1177 z) (Matrix.vecCons (v1183 z) (Matrix.vecCons (v1183 z) (Matrix.vecCons (v1183 z) (Matrix.vecCons (v1187 z) (Matrix.vecCons (v1183 z) (Matrix.vecCons (v1189 z) (Matrix.vecCons (v1191 z) (Matrix.vecCons (v1194 z) (Matrix.vecCons (v1183 z) (Matrix.vecCons (v1183 z) (Matrix.vecCons (v1183 z) (Matrix.vecCons (v1183 z) (Matrix.vecCons (v1183 z) (Matrix.vecCons (v1183 z) (Matrix.vecCons (v1183 z) Matrix.vecEmpty)))))))))))))))) : Fin 16 → ℝ) j) := by
  fin_cases j
  · exact e12_0 z
  · exact e12_1 z
  · exact e12_2 z
  · exact e12_3 z
  · exact e12_4 z
  · exact e12_5 z
  · exact e12_6 z
  · exact e12_7 z
  · exact e12_8 z
  · exact e12_9 z
  · exact e12_10 z
  · exact e12_11 z
  · exact e12_12 z
  · exact e12_13 z
  · exact e12_14 z
  · exact e12_15 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Upper.StressChart.StructuralRows
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Upper.StressChart.StructuralRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap eliminatedIndex gradient structuralBlock structuralMatrix)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

private theorem structural_row_13 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 13 j = -gradient (chartMap z) 0 (eliminatedIndex j) + gradient (chartMap z) 4 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e13_0 (z : Root.Vector) : structuralBlock z 13 0 = v1205 z := by
  rw [structural_row_13, Affines.Upper.StressChart.Circuit.a1205]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e13_1 (z : Root.Vector) : structuralBlock z 13 1 = v1209 z := by
  rw [structural_row_13, Affines.Upper.StressChart.Circuit.a1209]
  norm_num [eliminatedIndex, gradient]

theorem e13_2 (z : Root.Vector) : structuralBlock z 13 2 = v1209 z := by
  rw [structural_row_13, Affines.Upper.StressChart.Circuit.a1209]
  norm_num [eliminatedIndex, gradient]

theorem e13_3 (z : Root.Vector) : structuralBlock z 13 3 = v1209 z := by
  rw [structural_row_13, Affines.Upper.StressChart.Circuit.a1209]
  norm_num [eliminatedIndex, gradient]

theorem e13_4 (z : Root.Vector) : structuralBlock z 13 4 = v1215 z := by
  rw [structural_row_13, Affines.Upper.StressChart.Circuit.a1215]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e13_5 (z : Root.Vector) : structuralBlock z 13 5 = v1209 z := by
  rw [structural_row_13, Affines.Upper.StressChart.Circuit.a1209]
  norm_num [eliminatedIndex, gradient]

theorem e13_6 (z : Root.Vector) : structuralBlock z 13 6 = v1217 z := by
  rw [structural_row_13, Affines.Upper.StressChart.Circuit.a1217]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e13_7 (z : Root.Vector) : structuralBlock z 13 7 = v1219 z := by
  rw [structural_row_13, Affines.Upper.StressChart.Circuit.a1219]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e13_8 (z : Root.Vector) : structuralBlock z 13 8 = v1222 z := by
  rw [structural_row_13, Affines.Upper.StressChart.Circuit.a1222]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e13_9 (z : Root.Vector) : structuralBlock z 13 9 = v1209 z := by
  rw [structural_row_13, Affines.Upper.StressChart.Circuit.a1209]
  norm_num [eliminatedIndex, gradient]

theorem e13_10 (z : Root.Vector) : structuralBlock z 13 10 = v1209 z := by
  rw [structural_row_13, Affines.Upper.StressChart.Circuit.a1209]
  norm_num [eliminatedIndex, gradient]

theorem e13_11 (z : Root.Vector) : structuralBlock z 13 11 = v1209 z := by
  rw [structural_row_13, Affines.Upper.StressChart.Circuit.a1209]
  norm_num [eliminatedIndex, gradient]

theorem e13_12 (z : Root.Vector) : structuralBlock z 13 12 = v1209 z := by
  rw [structural_row_13, Affines.Upper.StressChart.Circuit.a1209]
  norm_num [eliminatedIndex, gradient]

theorem e13_13 (z : Root.Vector) : structuralBlock z 13 13 = v1209 z := by
  rw [structural_row_13, Affines.Upper.StressChart.Circuit.a1209]
  norm_num [eliminatedIndex, gradient]

theorem e13_14 (z : Root.Vector) : structuralBlock z 13 14 = v1209 z := by
  rw [structural_row_13, Affines.Upper.StressChart.Circuit.a1209]
  norm_num [eliminatedIndex, gradient]

theorem e13_15 (z : Root.Vector) : structuralBlock z 13 15 = v1209 z := by
  rw [structural_row_13, Affines.Upper.StressChart.Circuit.a1209]
  norm_num [eliminatedIndex, gradient]

theorem row13 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 13 j = (((Matrix.vecCons (v1205 z) (Matrix.vecCons (v1209 z) (Matrix.vecCons (v1209 z) (Matrix.vecCons (v1209 z) (Matrix.vecCons (v1215 z) (Matrix.vecCons (v1209 z) (Matrix.vecCons (v1217 z) (Matrix.vecCons (v1219 z) (Matrix.vecCons (v1222 z) (Matrix.vecCons (v1209 z) (Matrix.vecCons (v1209 z) (Matrix.vecCons (v1209 z) (Matrix.vecCons (v1209 z) (Matrix.vecCons (v1209 z) (Matrix.vecCons (v1209 z) (Matrix.vecCons (v1209 z) Matrix.vecEmpty)))))))))))))))) : Fin 16 → ℝ) j) := by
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

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Upper.StressChart.StructuralRows
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Upper.StressChart.StructuralRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap eliminatedIndex gradient structuralBlock structuralMatrix)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

private theorem structural_row_14 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 14 j = -gradient (chartMap z) 0 (eliminatedIndex j) + gradient (chartMap z) 14 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e14_0 (z : Root.Vector) : structuralBlock z 14 0 = v1232 z := by
  rw [structural_row_14, Affines.Upper.StressChart.Circuit.a1232]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e14_1 (z : Root.Vector) : structuralBlock z 14 1 = v1236 z := by
  rw [structural_row_14, Affines.Upper.StressChart.Circuit.a1236]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e14_2 (z : Root.Vector) : structuralBlock z 14 2 = v1239 z := by
  rw [structural_row_14, Affines.Upper.StressChart.Circuit.a1239]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e14_3 (z : Root.Vector) : structuralBlock z 14 3 = v1240 z := by
  rw [structural_row_14, Affines.Upper.StressChart.Circuit.a1240]
  norm_num [eliminatedIndex, gradient]

theorem e14_4 (z : Root.Vector) : structuralBlock z 14 4 = v1240 z := by
  rw [structural_row_14, Affines.Upper.StressChart.Circuit.a1240]
  norm_num [eliminatedIndex, gradient]

theorem e14_5 (z : Root.Vector) : structuralBlock z 14 5 = v1240 z := by
  rw [structural_row_14, Affines.Upper.StressChart.Circuit.a1240]
  norm_num [eliminatedIndex, gradient]

theorem e14_6 (z : Root.Vector) : structuralBlock z 14 6 = v1241 z := by
  rw [structural_row_14, Affines.Upper.StressChart.Circuit.a1241]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e14_7 (z : Root.Vector) : structuralBlock z 14 7 = v1242 z := by
  rw [structural_row_14, Affines.Upper.StressChart.Circuit.a1242]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e14_8 (z : Root.Vector) : structuralBlock z 14 8 = v1240 z := by
  rw [structural_row_14, Affines.Upper.StressChart.Circuit.a1240]
  norm_num [eliminatedIndex, gradient]

theorem e14_9 (z : Root.Vector) : structuralBlock z 14 9 = v1240 z := by
  rw [structural_row_14, Affines.Upper.StressChart.Circuit.a1240]
  norm_num [eliminatedIndex, gradient]

theorem e14_10 (z : Root.Vector) : structuralBlock z 14 10 = v1240 z := by
  rw [structural_row_14, Affines.Upper.StressChart.Circuit.a1240]
  norm_num [eliminatedIndex, gradient]

theorem e14_11 (z : Root.Vector) : structuralBlock z 14 11 = v1240 z := by
  rw [structural_row_14, Affines.Upper.StressChart.Circuit.a1240]
  norm_num [eliminatedIndex, gradient]

theorem e14_12 (z : Root.Vector) : structuralBlock z 14 12 = v1245 z := by
  rw [structural_row_14, Affines.Upper.StressChart.Circuit.a1245]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e14_13 (z : Root.Vector) : structuralBlock z 14 13 = v1239 z := by
  rw [structural_row_14, Affines.Upper.StressChart.Circuit.a1239]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e14_14 (z : Root.Vector) : structuralBlock z 14 14 = v1240 z := by
  rw [structural_row_14, Affines.Upper.StressChart.Circuit.a1240]
  norm_num [eliminatedIndex, gradient]

theorem e14_15 (z : Root.Vector) : structuralBlock z 14 15 = v1240 z := by
  rw [structural_row_14, Affines.Upper.StressChart.Circuit.a1240]
  norm_num [eliminatedIndex, gradient]

theorem row14 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 14 j = (((Matrix.vecCons (v1232 z) (Matrix.vecCons (v1236 z) (Matrix.vecCons (v1239 z) (Matrix.vecCons (v1240 z) (Matrix.vecCons (v1240 z) (Matrix.vecCons (v1240 z) (Matrix.vecCons (v1241 z) (Matrix.vecCons (v1242 z) (Matrix.vecCons (v1240 z) (Matrix.vecCons (v1240 z) (Matrix.vecCons (v1240 z) (Matrix.vecCons (v1240 z) (Matrix.vecCons (v1245 z) (Matrix.vecCons (v1239 z) (Matrix.vecCons (v1240 z) (Matrix.vecCons (v1240 z) Matrix.vecEmpty)))))))))))))))) : Fin 16 → ℝ) j) := by
  fin_cases j
  · exact e14_0 z
  · exact e14_1 z
  · exact e14_2 z
  · exact e14_3 z
  · exact e14_4 z
  · exact e14_5 z
  · exact e14_6 z
  · exact e14_7 z
  · exact e14_8 z
  · exact e14_9 z
  · exact e14_10 z
  · exact e14_11 z
  · exact e14_12 z
  · exact e14_13 z
  · exact e14_14 z
  · exact e14_15 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Upper.StressChart.StructuralRows
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Upper.StressChart.StructuralRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap eliminatedIndex gradient structuralBlock structuralMatrix)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

private theorem structural_row_15 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 15 j = -gradient (chartMap z) 0 (eliminatedIndex j) + gradient (chartMap z) 15 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e15_0 (z : Root.Vector) : structuralBlock z 15 0 = v1251 z := by
  rw [structural_row_15, Affines.Upper.StressChart.Circuit.a1251]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e15_1 (z : Root.Vector) : structuralBlock z 15 1 = v1255 z := by
  rw [structural_row_15, Affines.Upper.StressChart.Circuit.a1255]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e15_2 (z : Root.Vector) : structuralBlock z 15 2 = v1258 z := by
  rw [structural_row_15, Affines.Upper.StressChart.Circuit.a1258]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e15_3 (z : Root.Vector) : structuralBlock z 15 3 = v1259 z := by
  rw [structural_row_15, Affines.Upper.StressChart.Circuit.a1259]
  norm_num [eliminatedIndex, gradient]

theorem e15_4 (z : Root.Vector) : structuralBlock z 15 4 = v1259 z := by
  rw [structural_row_15, Affines.Upper.StressChart.Circuit.a1259]
  norm_num [eliminatedIndex, gradient]

theorem e15_5 (z : Root.Vector) : structuralBlock z 15 5 = v1259 z := by
  rw [structural_row_15, Affines.Upper.StressChart.Circuit.a1259]
  norm_num [eliminatedIndex, gradient]

theorem e15_6 (z : Root.Vector) : structuralBlock z 15 6 = v1260 z := by
  rw [structural_row_15, Affines.Upper.StressChart.Circuit.a1260]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e15_7 (z : Root.Vector) : structuralBlock z 15 7 = v1261 z := by
  rw [structural_row_15, Affines.Upper.StressChart.Circuit.a1261]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e15_8 (z : Root.Vector) : structuralBlock z 15 8 = v1259 z := by
  rw [structural_row_15, Affines.Upper.StressChart.Circuit.a1259]
  norm_num [eliminatedIndex, gradient]

theorem e15_9 (z : Root.Vector) : structuralBlock z 15 9 = v1259 z := by
  rw [structural_row_15, Affines.Upper.StressChart.Circuit.a1259]
  norm_num [eliminatedIndex, gradient]

theorem e15_10 (z : Root.Vector) : structuralBlock z 15 10 = v1259 z := by
  rw [structural_row_15, Affines.Upper.StressChart.Circuit.a1259]
  norm_num [eliminatedIndex, gradient]

theorem e15_11 (z : Root.Vector) : structuralBlock z 15 11 = v1259 z := by
  rw [structural_row_15, Affines.Upper.StressChart.Circuit.a1259]
  norm_num [eliminatedIndex, gradient]

theorem e15_12 (z : Root.Vector) : structuralBlock z 15 12 = v1259 z := by
  rw [structural_row_15, Affines.Upper.StressChart.Circuit.a1259]
  norm_num [eliminatedIndex, gradient]

theorem e15_13 (z : Root.Vector) : structuralBlock z 15 13 = v1259 z := by
  rw [structural_row_15, Affines.Upper.StressChart.Circuit.a1259]
  norm_num [eliminatedIndex, gradient]

theorem e15_14 (z : Root.Vector) : structuralBlock z 15 14 = v1264 z := by
  rw [structural_row_15, Affines.Upper.StressChart.Circuit.a1264]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e15_15 (z : Root.Vector) : structuralBlock z 15 15 = v1267 z := by
  rw [structural_row_15, Affines.Upper.StressChart.Circuit.a1267]
  norm_num [eliminatedIndex, gradient]
  ring

theorem row15 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 15 j = (((Matrix.vecCons (v1251 z) (Matrix.vecCons (v1255 z) (Matrix.vecCons (v1258 z) (Matrix.vecCons (v1259 z) (Matrix.vecCons (v1259 z) (Matrix.vecCons (v1259 z) (Matrix.vecCons (v1260 z) (Matrix.vecCons (v1261 z) (Matrix.vecCons (v1259 z) (Matrix.vecCons (v1259 z) (Matrix.vecCons (v1259 z) (Matrix.vecCons (v1259 z) (Matrix.vecCons (v1259 z) (Matrix.vecCons (v1259 z) (Matrix.vecCons (v1264 z) (Matrix.vecCons (v1267 z) Matrix.vecEmpty)))))))))))))))) : Fin 16 → ℝ) j) := by
  fin_cases j
  · exact e15_0 z
  · exact e15_1 z
  · exact e15_2 z
  · exact e15_3 z
  · exact e15_4 z
  · exact e15_5 z
  · exact e15_6 z
  · exact e15_7 z
  · exact e15_8 z
  · exact e15_9 z
  · exact e15_10 z
  · exact e15_11 z
  · exact e15_12 z
  · exact e15_13 z
  · exact e15_14 z
  · exact e15_15 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Upper.StressChart.StructuralRows
end
