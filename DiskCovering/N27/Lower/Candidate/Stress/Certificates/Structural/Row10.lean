module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.StructuralRows

open Circuit
open scoped Matrix BigOperators

private theorem structural_row (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 10 j = gradient (chartMap z) 17 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e10_0 (z : Root.Vector) : structuralBlock z 10 0 = v1163 z := by
  rw [structural_row, Circuit.Affines.a1163]
  norm_num [eliminatedIndex, gradient]

theorem e10_1 (z : Root.Vector) : structuralBlock z 10 1 = v1163 z := by
  rw [structural_row, Circuit.Affines.a1163]
  norm_num [eliminatedIndex, gradient]

theorem e10_2 (z : Root.Vector) : structuralBlock z 10 2 = v1163 z := by
  rw [structural_row, Circuit.Affines.a1163]
  norm_num [eliminatedIndex, gradient]

theorem e10_3 (z : Root.Vector) : structuralBlock z 10 3 = v1163 z := by
  rw [structural_row, Circuit.Affines.a1163]
  norm_num [eliminatedIndex, gradient]

theorem e10_4 (z : Root.Vector) : structuralBlock z 10 4 = v1163 z := by
  rw [structural_row, Circuit.Affines.a1163]
  norm_num [eliminatedIndex, gradient]

theorem e10_5 (z : Root.Vector) : structuralBlock z 10 5 = v1163 z := by
  rw [structural_row, Circuit.Affines.a1163]
  norm_num [eliminatedIndex, gradient]

theorem e10_6 (z : Root.Vector) : structuralBlock z 10 6 = v1163 z := by
  rw [structural_row, Circuit.Affines.a1163]
  norm_num [eliminatedIndex, gradient]

theorem e10_7 (z : Root.Vector) : structuralBlock z 10 7 = v1163 z := by
  rw [structural_row, Circuit.Affines.a1163]
  norm_num [eliminatedIndex, gradient]

theorem e10_8 (z : Root.Vector) : structuralBlock z 10 8 = v1163 z := by
  rw [structural_row, Circuit.Affines.a1163]
  norm_num [eliminatedIndex, gradient]

theorem e10_9 (z : Root.Vector) : structuralBlock z 10 9 = v1163 z := by
  rw [structural_row, Circuit.Affines.a1163]
  norm_num [eliminatedIndex, gradient]

theorem e10_10 (z : Root.Vector) : structuralBlock z 10 10 = v1163 z := by
  rw [structural_row, Circuit.Affines.a1163]
  norm_num [eliminatedIndex, gradient]

theorem e10_11 (z : Root.Vector) : structuralBlock z 10 11 = v1163 z := by
  rw [structural_row, Circuit.Affines.a1163]
  norm_num [eliminatedIndex, gradient]

theorem e10_12 (z : Root.Vector) : structuralBlock z 10 12 = v1165 z := by
  rw [structural_row, Circuit.Affines.a1165]
  norm_num [eliminatedIndex, gradient]

theorem e10_13 (z : Root.Vector) : structuralBlock z 10 13 = v1167 z := by
  rw [structural_row, Circuit.Affines.a1167]
  norm_num [eliminatedIndex, gradient]

theorem e10_14 (z : Root.Vector) : structuralBlock z 10 14 = v1163 z := by
  rw [structural_row, Circuit.Affines.a1163]
  norm_num [eliminatedIndex, gradient]

theorem e10_15 (z : Root.Vector) : structuralBlock z 10 15 = v1163 z := by
  rw [structural_row, Circuit.Affines.a1163]
  norm_num [eliminatedIndex, gradient]

theorem row10 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 10 j = ((![v1163 z, v1163 z, v1163 z, v1163 z, v1163 z, v1163 z, v1163 z, v1163 z, v1163 z, v1163 z, v1163 z, v1163 z, v1165 z, v1167 z, v1163 z, v1163 z] : Fin 16 → ℝ) j) := by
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

end DiskCovering.N27.Upper.StressChart.StructuralRows
