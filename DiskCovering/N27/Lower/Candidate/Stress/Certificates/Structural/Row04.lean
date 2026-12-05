module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.StructuralRows

open Circuit
open scoped Matrix BigOperators

private theorem structural_row (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 4 j = gradient (chartMap z) 8 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e4_0 (z : Root.Vector) : structuralBlock z 4 0 = v1111 z := by
  rw [structural_row, Circuit.Affines.a1111]
  norm_num [eliminatedIndex, gradient]

theorem e4_1 (z : Root.Vector) : structuralBlock z 4 1 = v1111 z := by
  rw [structural_row, Circuit.Affines.a1111]
  norm_num [eliminatedIndex, gradient]

theorem e4_2 (z : Root.Vector) : structuralBlock z 4 2 = v1111 z := by
  rw [structural_row, Circuit.Affines.a1111]
  norm_num [eliminatedIndex, gradient]

theorem e4_3 (z : Root.Vector) : structuralBlock z 4 3 = v1111 z := by
  rw [structural_row, Circuit.Affines.a1111]
  norm_num [eliminatedIndex, gradient]

theorem e4_4 (z : Root.Vector) : structuralBlock z 4 4 = v1111 z := by
  rw [structural_row, Circuit.Affines.a1111]
  norm_num [eliminatedIndex, gradient]

theorem e4_5 (z : Root.Vector) : structuralBlock z 4 5 = v1111 z := by
  rw [structural_row, Circuit.Affines.a1111]
  norm_num [eliminatedIndex, gradient]

theorem e4_6 (z : Root.Vector) : structuralBlock z 4 6 = v1111 z := by
  rw [structural_row, Circuit.Affines.a1111]
  norm_num [eliminatedIndex, gradient]

theorem e4_7 (z : Root.Vector) : structuralBlock z 4 7 = v1111 z := by
  rw [structural_row, Circuit.Affines.a1111]
  norm_num [eliminatedIndex, gradient]

theorem e4_8 (z : Root.Vector) : structuralBlock z 4 8 = v1111 z := by
  rw [structural_row, Circuit.Affines.a1111]
  norm_num [eliminatedIndex, gradient]

theorem e4_9 (z : Root.Vector) : structuralBlock z 4 9 = v1111 z := by
  rw [structural_row, Circuit.Affines.a1111]
  norm_num [eliminatedIndex, gradient]

theorem e4_10 (z : Root.Vector) : structuralBlock z 4 10 = v1115 z := by
  rw [structural_row, Circuit.Affines.a1115]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e4_11 (z : Root.Vector) : structuralBlock z 4 11 = v1111 z := by
  rw [structural_row, Circuit.Affines.a1111]
  norm_num [eliminatedIndex, gradient]

theorem e4_12 (z : Root.Vector) : structuralBlock z 4 12 = v1111 z := by
  rw [structural_row, Circuit.Affines.a1111]
  norm_num [eliminatedIndex, gradient]

theorem e4_13 (z : Root.Vector) : structuralBlock z 4 13 = v1111 z := by
  rw [structural_row, Circuit.Affines.a1111]
  norm_num [eliminatedIndex, gradient]

theorem e4_14 (z : Root.Vector) : structuralBlock z 4 14 = v1111 z := by
  rw [structural_row, Circuit.Affines.a1111]
  norm_num [eliminatedIndex, gradient]

theorem e4_15 (z : Root.Vector) : structuralBlock z 4 15 = v1111 z := by
  rw [structural_row, Circuit.Affines.a1111]
  norm_num [eliminatedIndex, gradient]

theorem row4 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 4 j = ((![v1111 z, v1111 z, v1111 z, v1111 z, v1111 z, v1111 z, v1111 z, v1111 z, v1111 z, v1111 z, v1115 z, v1111 z, v1111 z, v1111 z, v1111 z, v1111 z] : Fin 16 → ℝ) j) := by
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

end DiskCovering.N27.Upper.StressChart.StructuralRows
