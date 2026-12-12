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

private theorem structural_row_00 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 0 j = gradient (chartMap z) 2 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e0_0 (z : Root.Vector) : structuralBlock z 0 0 = v1073 z := by
  rw [structural_row_00, Affines.Upper.StressChart.Circuit.a1073]
  norm_num [eliminatedIndex, gradient]

theorem e0_1 (z : Root.Vector) : structuralBlock z 0 1 = v1075 z := by
  rw [structural_row_00, Affines.Upper.StressChart.Circuit.a1075]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e0_2 (z : Root.Vector) : structuralBlock z 0 2 = v1077 z := by
  rw [structural_row_00, Affines.Upper.StressChart.Circuit.a1077]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e0_3 (z : Root.Vector) : structuralBlock z 0 3 = v1073 z := by
  rw [structural_row_00, Affines.Upper.StressChart.Circuit.a1073]
  norm_num [eliminatedIndex, gradient]

theorem e0_4 (z : Root.Vector) : structuralBlock z 0 4 = v1073 z := by
  rw [structural_row_00, Affines.Upper.StressChart.Circuit.a1073]
  norm_num [eliminatedIndex, gradient]

theorem e0_5 (z : Root.Vector) : structuralBlock z 0 5 = v1073 z := by
  rw [structural_row_00, Affines.Upper.StressChart.Circuit.a1073]
  norm_num [eliminatedIndex, gradient]

theorem e0_6 (z : Root.Vector) : structuralBlock z 0 6 = v1079 z := by
  rw [structural_row_00, Affines.Upper.StressChart.Circuit.a1079]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e0_7 (z : Root.Vector) : structuralBlock z 0 7 = v1077 z := by
  rw [structural_row_00, Affines.Upper.StressChart.Circuit.a1077]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e0_8 (z : Root.Vector) : structuralBlock z 0 8 = v1073 z := by
  rw [structural_row_00, Affines.Upper.StressChart.Circuit.a1073]
  norm_num [eliminatedIndex, gradient]

theorem e0_9 (z : Root.Vector) : structuralBlock z 0 9 = v1073 z := by
  rw [structural_row_00, Affines.Upper.StressChart.Circuit.a1073]
  norm_num [eliminatedIndex, gradient]

theorem e0_10 (z : Root.Vector) : structuralBlock z 0 10 = v1073 z := by
  rw [structural_row_00, Affines.Upper.StressChart.Circuit.a1073]
  norm_num [eliminatedIndex, gradient]

theorem e0_11 (z : Root.Vector) : structuralBlock z 0 11 = v1073 z := by
  rw [structural_row_00, Affines.Upper.StressChart.Circuit.a1073]
  norm_num [eliminatedIndex, gradient]

theorem e0_12 (z : Root.Vector) : structuralBlock z 0 12 = v1073 z := by
  rw [structural_row_00, Affines.Upper.StressChart.Circuit.a1073]
  norm_num [eliminatedIndex, gradient]

theorem e0_13 (z : Root.Vector) : structuralBlock z 0 13 = v1073 z := by
  rw [structural_row_00, Affines.Upper.StressChart.Circuit.a1073]
  norm_num [eliminatedIndex, gradient]

theorem e0_14 (z : Root.Vector) : structuralBlock z 0 14 = v1073 z := by
  rw [structural_row_00, Affines.Upper.StressChart.Circuit.a1073]
  norm_num [eliminatedIndex, gradient]

theorem e0_15 (z : Root.Vector) : structuralBlock z 0 15 = v1073 z := by
  rw [structural_row_00, Affines.Upper.StressChart.Circuit.a1073]
  norm_num [eliminatedIndex, gradient]

theorem row0 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 0 j = (((Matrix.vecCons (v1073 z) (Matrix.vecCons (v1075 z) (Matrix.vecCons (v1077 z) (Matrix.vecCons (v1073 z) (Matrix.vecCons (v1073 z) (Matrix.vecCons (v1073 z) (Matrix.vecCons (v1079 z) (Matrix.vecCons (v1077 z) (Matrix.vecCons (v1073 z) (Matrix.vecCons (v1073 z) (Matrix.vecCons (v1073 z) (Matrix.vecCons (v1073 z) (Matrix.vecCons (v1073 z) (Matrix.vecCons (v1073 z) (Matrix.vecCons (v1073 z) (Matrix.vecCons (v1073 z) Matrix.vecEmpty)))))))))))))))) : Fin 16 → ℝ) j) := by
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

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Upper.StressChart.StructuralRows
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Upper.StressChart.StructuralRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap eliminatedIndex gradient structuralBlock structuralMatrix)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

private theorem structural_row_01 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 1 j = gradient (chartMap z) 5 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e1_0 (z : Root.Vector) : structuralBlock z 1 0 = v1083 z := by
  rw [structural_row_01, Affines.Upper.StressChart.Circuit.a1083]
  norm_num [eliminatedIndex, gradient]

theorem e1_1 (z : Root.Vector) : structuralBlock z 1 1 = v1083 z := by
  rw [structural_row_01, Affines.Upper.StressChart.Circuit.a1083]
  norm_num [eliminatedIndex, gradient]

theorem e1_2 (z : Root.Vector) : structuralBlock z 1 2 = v1083 z := by
  rw [structural_row_01, Affines.Upper.StressChart.Circuit.a1083]
  norm_num [eliminatedIndex, gradient]

theorem e1_3 (z : Root.Vector) : structuralBlock z 1 3 = v1083 z := by
  rw [structural_row_01, Affines.Upper.StressChart.Circuit.a1083]
  norm_num [eliminatedIndex, gradient]

theorem e1_4 (z : Root.Vector) : structuralBlock z 1 4 = v1083 z := by
  rw [structural_row_01, Affines.Upper.StressChart.Circuit.a1083]
  norm_num [eliminatedIndex, gradient]

theorem e1_5 (z : Root.Vector) : structuralBlock z 1 5 = v1085 z := by
  rw [structural_row_01, Affines.Upper.StressChart.Circuit.a1085]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e1_6 (z : Root.Vector) : structuralBlock z 1 6 = v1083 z := by
  rw [structural_row_01, Affines.Upper.StressChart.Circuit.a1083]
  norm_num [eliminatedIndex, gradient]

theorem e1_7 (z : Root.Vector) : structuralBlock z 1 7 = v1083 z := by
  rw [structural_row_01, Affines.Upper.StressChart.Circuit.a1083]
  norm_num [eliminatedIndex, gradient]

theorem e1_8 (z : Root.Vector) : structuralBlock z 1 8 = v1087 z := by
  rw [structural_row_01, Affines.Upper.StressChart.Circuit.a1087]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e1_9 (z : Root.Vector) : structuralBlock z 1 9 = v1083 z := by
  rw [structural_row_01, Affines.Upper.StressChart.Circuit.a1083]
  norm_num [eliminatedIndex, gradient]

theorem e1_10 (z : Root.Vector) : structuralBlock z 1 10 = v1083 z := by
  rw [structural_row_01, Affines.Upper.StressChart.Circuit.a1083]
  norm_num [eliminatedIndex, gradient]

theorem e1_11 (z : Root.Vector) : structuralBlock z 1 11 = v1083 z := by
  rw [structural_row_01, Affines.Upper.StressChart.Circuit.a1083]
  norm_num [eliminatedIndex, gradient]

theorem e1_12 (z : Root.Vector) : structuralBlock z 1 12 = v1083 z := by
  rw [structural_row_01, Affines.Upper.StressChart.Circuit.a1083]
  norm_num [eliminatedIndex, gradient]

theorem e1_13 (z : Root.Vector) : structuralBlock z 1 13 = v1083 z := by
  rw [structural_row_01, Affines.Upper.StressChart.Circuit.a1083]
  norm_num [eliminatedIndex, gradient]

theorem e1_14 (z : Root.Vector) : structuralBlock z 1 14 = v1083 z := by
  rw [structural_row_01, Affines.Upper.StressChart.Circuit.a1083]
  norm_num [eliminatedIndex, gradient]

theorem e1_15 (z : Root.Vector) : structuralBlock z 1 15 = v1083 z := by
  rw [structural_row_01, Affines.Upper.StressChart.Circuit.a1083]
  norm_num [eliminatedIndex, gradient]

theorem row1 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 1 j = (((Matrix.vecCons (v1083 z) (Matrix.vecCons (v1083 z) (Matrix.vecCons (v1083 z) (Matrix.vecCons (v1083 z) (Matrix.vecCons (v1083 z) (Matrix.vecCons (v1085 z) (Matrix.vecCons (v1083 z) (Matrix.vecCons (v1083 z) (Matrix.vecCons (v1087 z) (Matrix.vecCons (v1083 z) (Matrix.vecCons (v1083 z) (Matrix.vecCons (v1083 z) (Matrix.vecCons (v1083 z) (Matrix.vecCons (v1083 z) (Matrix.vecCons (v1083 z) (Matrix.vecCons (v1083 z) Matrix.vecEmpty)))))))))))))))) : Fin 16 → ℝ) j) := by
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

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Upper.StressChart.StructuralRows
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Upper.StressChart.StructuralRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap eliminatedIndex gradient structuralBlock structuralMatrix)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

private theorem structural_row_02 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 2 j = gradient (chartMap z) 6 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e2_0 (z : Root.Vector) : structuralBlock z 2 0 = v1093 z := by
  rw [structural_row_02, Affines.Upper.StressChart.Circuit.a1093]
  norm_num [eliminatedIndex, gradient]

theorem e2_1 (z : Root.Vector) : structuralBlock z 2 1 = v1093 z := by
  rw [structural_row_02, Affines.Upper.StressChart.Circuit.a1093]
  norm_num [eliminatedIndex, gradient]

theorem e2_2 (z : Root.Vector) : structuralBlock z 2 2 = v1093 z := by
  rw [structural_row_02, Affines.Upper.StressChart.Circuit.a1093]
  norm_num [eliminatedIndex, gradient]

theorem e2_3 (z : Root.Vector) : structuralBlock z 2 3 = v1095 z := by
  rw [structural_row_02, Affines.Upper.StressChart.Circuit.a1095]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e2_4 (z : Root.Vector) : structuralBlock z 2 4 = v1093 z := by
  rw [structural_row_02, Affines.Upper.StressChart.Circuit.a1093]
  norm_num [eliminatedIndex, gradient]

theorem e2_5 (z : Root.Vector) : structuralBlock z 2 5 = v1093 z := by
  rw [structural_row_02, Affines.Upper.StressChart.Circuit.a1093]
  norm_num [eliminatedIndex, gradient]

theorem e2_6 (z : Root.Vector) : structuralBlock z 2 6 = v1093 z := by
  rw [structural_row_02, Affines.Upper.StressChart.Circuit.a1093]
  norm_num [eliminatedIndex, gradient]

theorem e2_7 (z : Root.Vector) : structuralBlock z 2 7 = v1093 z := by
  rw [structural_row_02, Affines.Upper.StressChart.Circuit.a1093]
  norm_num [eliminatedIndex, gradient]

theorem e2_8 (z : Root.Vector) : structuralBlock z 2 8 = v1093 z := by
  rw [structural_row_02, Affines.Upper.StressChart.Circuit.a1093]
  norm_num [eliminatedIndex, gradient]

theorem e2_9 (z : Root.Vector) : structuralBlock z 2 9 = v1097 z := by
  rw [structural_row_02, Affines.Upper.StressChart.Circuit.a1097]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e2_10 (z : Root.Vector) : structuralBlock z 2 10 = v1093 z := by
  rw [structural_row_02, Affines.Upper.StressChart.Circuit.a1093]
  norm_num [eliminatedIndex, gradient]

theorem e2_11 (z : Root.Vector) : structuralBlock z 2 11 = v1093 z := by
  rw [structural_row_02, Affines.Upper.StressChart.Circuit.a1093]
  norm_num [eliminatedIndex, gradient]

theorem e2_12 (z : Root.Vector) : structuralBlock z 2 12 = v1093 z := by
  rw [structural_row_02, Affines.Upper.StressChart.Circuit.a1093]
  norm_num [eliminatedIndex, gradient]

theorem e2_13 (z : Root.Vector) : structuralBlock z 2 13 = v1093 z := by
  rw [structural_row_02, Affines.Upper.StressChart.Circuit.a1093]
  norm_num [eliminatedIndex, gradient]

theorem e2_14 (z : Root.Vector) : structuralBlock z 2 14 = v1093 z := by
  rw [structural_row_02, Affines.Upper.StressChart.Circuit.a1093]
  norm_num [eliminatedIndex, gradient]

theorem e2_15 (z : Root.Vector) : structuralBlock z 2 15 = v1093 z := by
  rw [structural_row_02, Affines.Upper.StressChart.Circuit.a1093]
  norm_num [eliminatedIndex, gradient]

theorem row2 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 2 j = (((Matrix.vecCons (v1093 z) (Matrix.vecCons (v1093 z) (Matrix.vecCons (v1093 z) (Matrix.vecCons (v1095 z) (Matrix.vecCons (v1093 z) (Matrix.vecCons (v1093 z) (Matrix.vecCons (v1093 z) (Matrix.vecCons (v1093 z) (Matrix.vecCons (v1093 z) (Matrix.vecCons (v1097 z) (Matrix.vecCons (v1093 z) (Matrix.vecCons (v1093 z) (Matrix.vecCons (v1093 z) (Matrix.vecCons (v1093 z) (Matrix.vecCons (v1093 z) (Matrix.vecCons (v1093 z) Matrix.vecEmpty)))))))))))))))) : Fin 16 → ℝ) j) := by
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

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Upper.StressChart.StructuralRows
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Upper.StressChart.StructuralRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap eliminatedIndex gradient structuralBlock structuralMatrix)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

private theorem structural_row_03 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 3 j = gradient (chartMap z) 7 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e3_0 (z : Root.Vector) : structuralBlock z 3 0 = v1101 z := by
  rw [structural_row_03, Affines.Upper.StressChart.Circuit.a1101]
  norm_num [eliminatedIndex, gradient]

theorem e3_1 (z : Root.Vector) : structuralBlock z 3 1 = v1101 z := by
  rw [structural_row_03, Affines.Upper.StressChart.Circuit.a1101]
  norm_num [eliminatedIndex, gradient]

theorem e3_2 (z : Root.Vector) : structuralBlock z 3 2 = v1101 z := by
  rw [structural_row_03, Affines.Upper.StressChart.Circuit.a1101]
  norm_num [eliminatedIndex, gradient]

theorem e3_3 (z : Root.Vector) : structuralBlock z 3 3 = v1101 z := by
  rw [structural_row_03, Affines.Upper.StressChart.Circuit.a1101]
  norm_num [eliminatedIndex, gradient]

theorem e3_4 (z : Root.Vector) : structuralBlock z 3 4 = v1105 z := by
  rw [structural_row_03, Affines.Upper.StressChart.Circuit.a1105]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e3_5 (z : Root.Vector) : structuralBlock z 3 5 = v1101 z := by
  rw [structural_row_03, Affines.Upper.StressChart.Circuit.a1101]
  norm_num [eliminatedIndex, gradient]

theorem e3_6 (z : Root.Vector) : structuralBlock z 3 6 = v1101 z := by
  rw [structural_row_03, Affines.Upper.StressChart.Circuit.a1101]
  norm_num [eliminatedIndex, gradient]

theorem e3_7 (z : Root.Vector) : structuralBlock z 3 7 = v1101 z := by
  rw [structural_row_03, Affines.Upper.StressChart.Circuit.a1101]
  norm_num [eliminatedIndex, gradient]

theorem e3_8 (z : Root.Vector) : structuralBlock z 3 8 = v1101 z := by
  rw [structural_row_03, Affines.Upper.StressChart.Circuit.a1101]
  norm_num [eliminatedIndex, gradient]

theorem e3_9 (z : Root.Vector) : structuralBlock z 3 9 = v1107 z := by
  rw [structural_row_03, Affines.Upper.StressChart.Circuit.a1107]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e3_10 (z : Root.Vector) : structuralBlock z 3 10 = v1101 z := by
  rw [structural_row_03, Affines.Upper.StressChart.Circuit.a1101]
  norm_num [eliminatedIndex, gradient]

theorem e3_11 (z : Root.Vector) : structuralBlock z 3 11 = v1101 z := by
  rw [structural_row_03, Affines.Upper.StressChart.Circuit.a1101]
  norm_num [eliminatedIndex, gradient]

theorem e3_12 (z : Root.Vector) : structuralBlock z 3 12 = v1101 z := by
  rw [structural_row_03, Affines.Upper.StressChart.Circuit.a1101]
  norm_num [eliminatedIndex, gradient]

theorem e3_13 (z : Root.Vector) : structuralBlock z 3 13 = v1101 z := by
  rw [structural_row_03, Affines.Upper.StressChart.Circuit.a1101]
  norm_num [eliminatedIndex, gradient]

theorem e3_14 (z : Root.Vector) : structuralBlock z 3 14 = v1101 z := by
  rw [structural_row_03, Affines.Upper.StressChart.Circuit.a1101]
  norm_num [eliminatedIndex, gradient]

theorem e3_15 (z : Root.Vector) : structuralBlock z 3 15 = v1101 z := by
  rw [structural_row_03, Affines.Upper.StressChart.Circuit.a1101]
  norm_num [eliminatedIndex, gradient]

theorem row3 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 3 j = (((Matrix.vecCons (v1101 z) (Matrix.vecCons (v1101 z) (Matrix.vecCons (v1101 z) (Matrix.vecCons (v1101 z) (Matrix.vecCons (v1105 z) (Matrix.vecCons (v1101 z) (Matrix.vecCons (v1101 z) (Matrix.vecCons (v1101 z) (Matrix.vecCons (v1101 z) (Matrix.vecCons (v1107 z) (Matrix.vecCons (v1101 z) (Matrix.vecCons (v1101 z) (Matrix.vecCons (v1101 z) (Matrix.vecCons (v1101 z) (Matrix.vecCons (v1101 z) (Matrix.vecCons (v1101 z) Matrix.vecEmpty)))))))))))))))) : Fin 16 → ℝ) j) := by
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

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Upper.StressChart.StructuralRows
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Upper.StressChart.StructuralRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap eliminatedIndex gradient structuralBlock structuralMatrix)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

private theorem structural_row_04 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 4 j = gradient (chartMap z) 8 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e4_0 (z : Root.Vector) : structuralBlock z 4 0 = v1111 z := by
  rw [structural_row_04, Affines.Upper.StressChart.Circuit.a1111]
  norm_num [eliminatedIndex, gradient]

theorem e4_1 (z : Root.Vector) : structuralBlock z 4 1 = v1111 z := by
  rw [structural_row_04, Affines.Upper.StressChart.Circuit.a1111]
  norm_num [eliminatedIndex, gradient]

theorem e4_2 (z : Root.Vector) : structuralBlock z 4 2 = v1111 z := by
  rw [structural_row_04, Affines.Upper.StressChart.Circuit.a1111]
  norm_num [eliminatedIndex, gradient]

theorem e4_3 (z : Root.Vector) : structuralBlock z 4 3 = v1111 z := by
  rw [structural_row_04, Affines.Upper.StressChart.Circuit.a1111]
  norm_num [eliminatedIndex, gradient]

theorem e4_4 (z : Root.Vector) : structuralBlock z 4 4 = v1111 z := by
  rw [structural_row_04, Affines.Upper.StressChart.Circuit.a1111]
  norm_num [eliminatedIndex, gradient]

theorem e4_5 (z : Root.Vector) : structuralBlock z 4 5 = v1111 z := by
  rw [structural_row_04, Affines.Upper.StressChart.Circuit.a1111]
  norm_num [eliminatedIndex, gradient]

theorem e4_6 (z : Root.Vector) : structuralBlock z 4 6 = v1111 z := by
  rw [structural_row_04, Affines.Upper.StressChart.Circuit.a1111]
  norm_num [eliminatedIndex, gradient]

theorem e4_7 (z : Root.Vector) : structuralBlock z 4 7 = v1111 z := by
  rw [structural_row_04, Affines.Upper.StressChart.Circuit.a1111]
  norm_num [eliminatedIndex, gradient]

theorem e4_8 (z : Root.Vector) : structuralBlock z 4 8 = v1111 z := by
  rw [structural_row_04, Affines.Upper.StressChart.Circuit.a1111]
  norm_num [eliminatedIndex, gradient]

theorem e4_9 (z : Root.Vector) : structuralBlock z 4 9 = v1111 z := by
  rw [structural_row_04, Affines.Upper.StressChart.Circuit.a1111]
  norm_num [eliminatedIndex, gradient]

theorem e4_10 (z : Root.Vector) : structuralBlock z 4 10 = v1115 z := by
  rw [structural_row_04, Affines.Upper.StressChart.Circuit.a1115]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e4_11 (z : Root.Vector) : structuralBlock z 4 11 = v1111 z := by
  rw [structural_row_04, Affines.Upper.StressChart.Circuit.a1111]
  norm_num [eliminatedIndex, gradient]

theorem e4_12 (z : Root.Vector) : structuralBlock z 4 12 = v1111 z := by
  rw [structural_row_04, Affines.Upper.StressChart.Circuit.a1111]
  norm_num [eliminatedIndex, gradient]

theorem e4_13 (z : Root.Vector) : structuralBlock z 4 13 = v1111 z := by
  rw [structural_row_04, Affines.Upper.StressChart.Circuit.a1111]
  norm_num [eliminatedIndex, gradient]

theorem e4_14 (z : Root.Vector) : structuralBlock z 4 14 = v1111 z := by
  rw [structural_row_04, Affines.Upper.StressChart.Circuit.a1111]
  norm_num [eliminatedIndex, gradient]

theorem e4_15 (z : Root.Vector) : structuralBlock z 4 15 = v1111 z := by
  rw [structural_row_04, Affines.Upper.StressChart.Circuit.a1111]
  norm_num [eliminatedIndex, gradient]

theorem row4 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 4 j = (((Matrix.vecCons (v1111 z) (Matrix.vecCons (v1111 z) (Matrix.vecCons (v1111 z) (Matrix.vecCons (v1111 z) (Matrix.vecCons (v1111 z) (Matrix.vecCons (v1111 z) (Matrix.vecCons (v1111 z) (Matrix.vecCons (v1111 z) (Matrix.vecCons (v1111 z) (Matrix.vecCons (v1111 z) (Matrix.vecCons (v1115 z) (Matrix.vecCons (v1111 z) (Matrix.vecCons (v1111 z) (Matrix.vecCons (v1111 z) (Matrix.vecCons (v1111 z) (Matrix.vecCons (v1111 z) Matrix.vecEmpty)))))))))))))))) : Fin 16 → ℝ) j) := by
  fin_cases j
  · exact e4_0 z
  · exact e4_1 z
  · exact e4_2 z
  · exact e4_3 z
  · exact e4_4 z
  · exact e4_5 z
  · exact e4_6 z
  · exact e4_7 z
  · exact e4_8 z
  · exact e4_9 z
  · exact e4_10 z
  · exact e4_11 z
  · exact e4_12 z
  · exact e4_13 z
  · exact e4_14 z
  · exact e4_15 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Upper.StressChart.StructuralRows
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Upper.StressChart.StructuralRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap eliminatedIndex gradient structuralBlock structuralMatrix)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

private theorem structural_row_05 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 5 j = gradient (chartMap z) 9 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e5_0 (z : Root.Vector) : structuralBlock z 5 0 = v1119 z := by
  rw [structural_row_05, Affines.Upper.StressChart.Circuit.a1119]
  norm_num [eliminatedIndex, gradient]

theorem e5_1 (z : Root.Vector) : structuralBlock z 5 1 = v1119 z := by
  rw [structural_row_05, Affines.Upper.StressChart.Circuit.a1119]
  norm_num [eliminatedIndex, gradient]

theorem e5_2 (z : Root.Vector) : structuralBlock z 5 2 = v1119 z := by
  rw [structural_row_05, Affines.Upper.StressChart.Circuit.a1119]
  norm_num [eliminatedIndex, gradient]

theorem e5_3 (z : Root.Vector) : structuralBlock z 5 3 = v1119 z := by
  rw [structural_row_05, Affines.Upper.StressChart.Circuit.a1119]
  norm_num [eliminatedIndex, gradient]

theorem e5_4 (z : Root.Vector) : structuralBlock z 5 4 = v1119 z := by
  rw [structural_row_05, Affines.Upper.StressChart.Circuit.a1119]
  norm_num [eliminatedIndex, gradient]

theorem e5_5 (z : Root.Vector) : structuralBlock z 5 5 = v1121 z := by
  rw [structural_row_05, Affines.Upper.StressChart.Circuit.a1121]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e5_6 (z : Root.Vector) : structuralBlock z 5 6 = v1119 z := by
  rw [structural_row_05, Affines.Upper.StressChart.Circuit.a1119]
  norm_num [eliminatedIndex, gradient]

theorem e5_7 (z : Root.Vector) : structuralBlock z 5 7 = v1119 z := by
  rw [structural_row_05, Affines.Upper.StressChart.Circuit.a1119]
  norm_num [eliminatedIndex, gradient]

theorem e5_8 (z : Root.Vector) : structuralBlock z 5 8 = v1119 z := by
  rw [structural_row_05, Affines.Upper.StressChart.Circuit.a1119]
  norm_num [eliminatedIndex, gradient]

theorem e5_9 (z : Root.Vector) : structuralBlock z 5 9 = v1119 z := by
  rw [structural_row_05, Affines.Upper.StressChart.Circuit.a1119]
  norm_num [eliminatedIndex, gradient]

theorem e5_10 (z : Root.Vector) : structuralBlock z 5 10 = v1123 z := by
  rw [structural_row_05, Affines.Upper.StressChart.Circuit.a1123]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e5_11 (z : Root.Vector) : structuralBlock z 5 11 = v1119 z := by
  rw [structural_row_05, Affines.Upper.StressChart.Circuit.a1119]
  norm_num [eliminatedIndex, gradient]

theorem e5_12 (z : Root.Vector) : structuralBlock z 5 12 = v1119 z := by
  rw [structural_row_05, Affines.Upper.StressChart.Circuit.a1119]
  norm_num [eliminatedIndex, gradient]

theorem e5_13 (z : Root.Vector) : structuralBlock z 5 13 = v1119 z := by
  rw [structural_row_05, Affines.Upper.StressChart.Circuit.a1119]
  norm_num [eliminatedIndex, gradient]

theorem e5_14 (z : Root.Vector) : structuralBlock z 5 14 = v1119 z := by
  rw [structural_row_05, Affines.Upper.StressChart.Circuit.a1119]
  norm_num [eliminatedIndex, gradient]

theorem e5_15 (z : Root.Vector) : structuralBlock z 5 15 = v1119 z := by
  rw [structural_row_05, Affines.Upper.StressChart.Circuit.a1119]
  norm_num [eliminatedIndex, gradient]

theorem row5 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 5 j = (((Matrix.vecCons (v1119 z) (Matrix.vecCons (v1119 z) (Matrix.vecCons (v1119 z) (Matrix.vecCons (v1119 z) (Matrix.vecCons (v1119 z) (Matrix.vecCons (v1121 z) (Matrix.vecCons (v1119 z) (Matrix.vecCons (v1119 z) (Matrix.vecCons (v1119 z) (Matrix.vecCons (v1119 z) (Matrix.vecCons (v1123 z) (Matrix.vecCons (v1119 z) (Matrix.vecCons (v1119 z) (Matrix.vecCons (v1119 z) (Matrix.vecCons (v1119 z) (Matrix.vecCons (v1119 z) Matrix.vecEmpty)))))))))))))))) : Fin 16 → ℝ) j) := by
  fin_cases j
  · exact e5_0 z
  · exact e5_1 z
  · exact e5_2 z
  · exact e5_3 z
  · exact e5_4 z
  · exact e5_5 z
  · exact e5_6 z
  · exact e5_7 z
  · exact e5_8 z
  · exact e5_9 z
  · exact e5_10 z
  · exact e5_11 z
  · exact e5_12 z
  · exact e5_13 z
  · exact e5_14 z
  · exact e5_15 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Upper.StressChart.StructuralRows
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Upper.StressChart.StructuralRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap eliminatedIndex gradient structuralBlock structuralMatrix)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

private theorem structural_row_06 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 6 j = gradient (chartMap z) 10 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e6_0 (z : Root.Vector) : structuralBlock z 6 0 = v1127 z := by
  rw [structural_row_06, Affines.Upper.StressChart.Circuit.a1127]
  norm_num [eliminatedIndex, gradient]

theorem e6_1 (z : Root.Vector) : structuralBlock z 6 1 = v1127 z := by
  rw [structural_row_06, Affines.Upper.StressChart.Circuit.a1127]
  norm_num [eliminatedIndex, gradient]

theorem e6_2 (z : Root.Vector) : structuralBlock z 6 2 = v1127 z := by
  rw [structural_row_06, Affines.Upper.StressChart.Circuit.a1127]
  norm_num [eliminatedIndex, gradient]

theorem e6_3 (z : Root.Vector) : structuralBlock z 6 3 = v1127 z := by
  rw [structural_row_06, Affines.Upper.StressChart.Circuit.a1127]
  norm_num [eliminatedIndex, gradient]

theorem e6_4 (z : Root.Vector) : structuralBlock z 6 4 = v1127 z := by
  rw [structural_row_06, Affines.Upper.StressChart.Circuit.a1127]
  norm_num [eliminatedIndex, gradient]

theorem e6_5 (z : Root.Vector) : structuralBlock z 6 5 = v1127 z := by
  rw [structural_row_06, Affines.Upper.StressChart.Circuit.a1127]
  norm_num [eliminatedIndex, gradient]

theorem e6_6 (z : Root.Vector) : structuralBlock z 6 6 = v1127 z := by
  rw [structural_row_06, Affines.Upper.StressChart.Circuit.a1127]
  norm_num [eliminatedIndex, gradient]

theorem e6_7 (z : Root.Vector) : structuralBlock z 6 7 = v1127 z := by
  rw [structural_row_06, Affines.Upper.StressChart.Circuit.a1127]
  norm_num [eliminatedIndex, gradient]

theorem e6_8 (z : Root.Vector) : structuralBlock z 6 8 = v1127 z := by
  rw [structural_row_06, Affines.Upper.StressChart.Circuit.a1127]
  norm_num [eliminatedIndex, gradient]

theorem e6_9 (z : Root.Vector) : structuralBlock z 6 9 = v1127 z := by
  rw [structural_row_06, Affines.Upper.StressChart.Circuit.a1127]
  norm_num [eliminatedIndex, gradient]

theorem e6_10 (z : Root.Vector) : structuralBlock z 6 10 = v1127 z := by
  rw [structural_row_06, Affines.Upper.StressChart.Circuit.a1127]
  norm_num [eliminatedIndex, gradient]

theorem e6_11 (z : Root.Vector) : structuralBlock z 6 11 = v1129 z := by
  rw [structural_row_06, Affines.Upper.StressChart.Circuit.a1129]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e6_12 (z : Root.Vector) : structuralBlock z 6 12 = v1127 z := by
  rw [structural_row_06, Affines.Upper.StressChart.Circuit.a1127]
  norm_num [eliminatedIndex, gradient]

theorem e6_13 (z : Root.Vector) : structuralBlock z 6 13 = v1127 z := by
  rw [structural_row_06, Affines.Upper.StressChart.Circuit.a1127]
  norm_num [eliminatedIndex, gradient]

theorem e6_14 (z : Root.Vector) : structuralBlock z 6 14 = v1127 z := by
  rw [structural_row_06, Affines.Upper.StressChart.Circuit.a1127]
  norm_num [eliminatedIndex, gradient]

theorem e6_15 (z : Root.Vector) : structuralBlock z 6 15 = v1127 z := by
  rw [structural_row_06, Affines.Upper.StressChart.Circuit.a1127]
  norm_num [eliminatedIndex, gradient]

theorem row6 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 6 j = (((Matrix.vecCons (v1127 z) (Matrix.vecCons (v1127 z) (Matrix.vecCons (v1127 z) (Matrix.vecCons (v1127 z) (Matrix.vecCons (v1127 z) (Matrix.vecCons (v1127 z) (Matrix.vecCons (v1127 z) (Matrix.vecCons (v1127 z) (Matrix.vecCons (v1127 z) (Matrix.vecCons (v1127 z) (Matrix.vecCons (v1127 z) (Matrix.vecCons (v1129 z) (Matrix.vecCons (v1127 z) (Matrix.vecCons (v1127 z) (Matrix.vecCons (v1127 z) (Matrix.vecCons (v1127 z) Matrix.vecEmpty)))))))))))))))) : Fin 16 → ℝ) j) := by
  fin_cases j
  · exact e6_0 z
  · exact e6_1 z
  · exact e6_2 z
  · exact e6_3 z
  · exact e6_4 z
  · exact e6_5 z
  · exact e6_6 z
  · exact e6_7 z
  · exact e6_8 z
  · exact e6_9 z
  · exact e6_10 z
  · exact e6_11 z
  · exact e6_12 z
  · exact e6_13 z
  · exact e6_14 z
  · exact e6_15 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Upper.StressChart.StructuralRows
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Upper.StressChart.StructuralRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap eliminatedIndex gradient structuralBlock structuralMatrix)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

private theorem structural_row_07 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 7 j = gradient (chartMap z) 11 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e7_0 (z : Root.Vector) : structuralBlock z 7 0 = v1133 z := by
  rw [structural_row_07, Affines.Upper.StressChart.Circuit.a1133]
  norm_num [eliminatedIndex, gradient]

theorem e7_1 (z : Root.Vector) : structuralBlock z 7 1 = v1133 z := by
  rw [structural_row_07, Affines.Upper.StressChart.Circuit.a1133]
  norm_num [eliminatedIndex, gradient]

theorem e7_2 (z : Root.Vector) : structuralBlock z 7 2 = v1133 z := by
  rw [structural_row_07, Affines.Upper.StressChart.Circuit.a1133]
  norm_num [eliminatedIndex, gradient]

theorem e7_3 (z : Root.Vector) : structuralBlock z 7 3 = v1133 z := by
  rw [structural_row_07, Affines.Upper.StressChart.Circuit.a1133]
  norm_num [eliminatedIndex, gradient]

theorem e7_4 (z : Root.Vector) : structuralBlock z 7 4 = v1137 z := by
  rw [structural_row_07, Affines.Upper.StressChart.Circuit.a1137]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e7_5 (z : Root.Vector) : structuralBlock z 7 5 = v1133 z := by
  rw [structural_row_07, Affines.Upper.StressChart.Circuit.a1133]
  norm_num [eliminatedIndex, gradient]

theorem e7_6 (z : Root.Vector) : structuralBlock z 7 6 = v1133 z := by
  rw [structural_row_07, Affines.Upper.StressChart.Circuit.a1133]
  norm_num [eliminatedIndex, gradient]

theorem e7_7 (z : Root.Vector) : structuralBlock z 7 7 = v1133 z := by
  rw [structural_row_07, Affines.Upper.StressChart.Circuit.a1133]
  norm_num [eliminatedIndex, gradient]

theorem e7_8 (z : Root.Vector) : structuralBlock z 7 8 = v1133 z := by
  rw [structural_row_07, Affines.Upper.StressChart.Circuit.a1133]
  norm_num [eliminatedIndex, gradient]

theorem e7_9 (z : Root.Vector) : structuralBlock z 7 9 = v1133 z := by
  rw [structural_row_07, Affines.Upper.StressChart.Circuit.a1133]
  norm_num [eliminatedIndex, gradient]

theorem e7_10 (z : Root.Vector) : structuralBlock z 7 10 = v1133 z := by
  rw [structural_row_07, Affines.Upper.StressChart.Circuit.a1133]
  norm_num [eliminatedIndex, gradient]

theorem e7_11 (z : Root.Vector) : structuralBlock z 7 11 = v1139 z := by
  rw [structural_row_07, Affines.Upper.StressChart.Circuit.a1139]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e7_12 (z : Root.Vector) : structuralBlock z 7 12 = v1133 z := by
  rw [structural_row_07, Affines.Upper.StressChart.Circuit.a1133]
  norm_num [eliminatedIndex, gradient]

theorem e7_13 (z : Root.Vector) : structuralBlock z 7 13 = v1133 z := by
  rw [structural_row_07, Affines.Upper.StressChart.Circuit.a1133]
  norm_num [eliminatedIndex, gradient]

theorem e7_14 (z : Root.Vector) : structuralBlock z 7 14 = v1133 z := by
  rw [structural_row_07, Affines.Upper.StressChart.Circuit.a1133]
  norm_num [eliminatedIndex, gradient]

theorem e7_15 (z : Root.Vector) : structuralBlock z 7 15 = v1133 z := by
  rw [structural_row_07, Affines.Upper.StressChart.Circuit.a1133]
  norm_num [eliminatedIndex, gradient]

theorem row7 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 7 j = (((Matrix.vecCons (v1133 z) (Matrix.vecCons (v1133 z) (Matrix.vecCons (v1133 z) (Matrix.vecCons (v1133 z) (Matrix.vecCons (v1137 z) (Matrix.vecCons (v1133 z) (Matrix.vecCons (v1133 z) (Matrix.vecCons (v1133 z) (Matrix.vecCons (v1133 z) (Matrix.vecCons (v1133 z) (Matrix.vecCons (v1133 z) (Matrix.vecCons (v1139 z) (Matrix.vecCons (v1133 z) (Matrix.vecCons (v1133 z) (Matrix.vecCons (v1133 z) (Matrix.vecCons (v1133 z) Matrix.vecEmpty)))))))))))))))) : Fin 16 → ℝ) j) := by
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

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Structural.Upper.StressChart.StructuralRows
end
