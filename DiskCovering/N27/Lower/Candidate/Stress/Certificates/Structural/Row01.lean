module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.StructuralRows

open Circuit
open scoped Matrix BigOperators

private theorem structural_row (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 1 j = gradient (chartMap z) 5 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e1_0 (z : Root.Vector) : structuralBlock z 1 0 = v1083 z := by
  rw [structural_row, Circuit.Affines.a1083]
  norm_num [eliminatedIndex, gradient]

theorem e1_1 (z : Root.Vector) : structuralBlock z 1 1 = v1083 z := by
  rw [structural_row, Circuit.Affines.a1083]
  norm_num [eliminatedIndex, gradient]

theorem e1_2 (z : Root.Vector) : structuralBlock z 1 2 = v1083 z := by
  rw [structural_row, Circuit.Affines.a1083]
  norm_num [eliminatedIndex, gradient]

theorem e1_3 (z : Root.Vector) : structuralBlock z 1 3 = v1083 z := by
  rw [structural_row, Circuit.Affines.a1083]
  norm_num [eliminatedIndex, gradient]

theorem e1_4 (z : Root.Vector) : structuralBlock z 1 4 = v1083 z := by
  rw [structural_row, Circuit.Affines.a1083]
  norm_num [eliminatedIndex, gradient]

theorem e1_5 (z : Root.Vector) : structuralBlock z 1 5 = v1085 z := by
  rw [structural_row, Circuit.Affines.a1085]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e1_6 (z : Root.Vector) : structuralBlock z 1 6 = v1083 z := by
  rw [structural_row, Circuit.Affines.a1083]
  norm_num [eliminatedIndex, gradient]

theorem e1_7 (z : Root.Vector) : structuralBlock z 1 7 = v1083 z := by
  rw [structural_row, Circuit.Affines.a1083]
  norm_num [eliminatedIndex, gradient]

theorem e1_8 (z : Root.Vector) : structuralBlock z 1 8 = v1087 z := by
  rw [structural_row, Circuit.Affines.a1087]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e1_9 (z : Root.Vector) : structuralBlock z 1 9 = v1083 z := by
  rw [structural_row, Circuit.Affines.a1083]
  norm_num [eliminatedIndex, gradient]

theorem e1_10 (z : Root.Vector) : structuralBlock z 1 10 = v1083 z := by
  rw [structural_row, Circuit.Affines.a1083]
  norm_num [eliminatedIndex, gradient]

theorem e1_11 (z : Root.Vector) : structuralBlock z 1 11 = v1083 z := by
  rw [structural_row, Circuit.Affines.a1083]
  norm_num [eliminatedIndex, gradient]

theorem e1_12 (z : Root.Vector) : structuralBlock z 1 12 = v1083 z := by
  rw [structural_row, Circuit.Affines.a1083]
  norm_num [eliminatedIndex, gradient]

theorem e1_13 (z : Root.Vector) : structuralBlock z 1 13 = v1083 z := by
  rw [structural_row, Circuit.Affines.a1083]
  norm_num [eliminatedIndex, gradient]

theorem e1_14 (z : Root.Vector) : structuralBlock z 1 14 = v1083 z := by
  rw [structural_row, Circuit.Affines.a1083]
  norm_num [eliminatedIndex, gradient]

theorem e1_15 (z : Root.Vector) : structuralBlock z 1 15 = v1083 z := by
  rw [structural_row, Circuit.Affines.a1083]
  norm_num [eliminatedIndex, gradient]

theorem row1 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 1 j = ((![v1083 z, v1083 z, v1083 z, v1083 z, v1083 z, v1085 z, v1083 z, v1083 z, v1087 z, v1083 z, v1083 z, v1083 z, v1083 z, v1083 z, v1083 z, v1083 z] : Fin 16 → ℝ) j) := by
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

end DiskCovering.N27.Upper.StressChart.StructuralRows
