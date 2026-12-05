module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.StructuralRows

open Circuit
open scoped Matrix BigOperators

private theorem structural_row (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 8 j = gradient (chartMap z) 12 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e8_0 (z : Root.Vector) : structuralBlock z 8 0 = v1143 z := by
  rw [structural_row, Circuit.Affines.a1143]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e8_1 (z : Root.Vector) : structuralBlock z 8 1 = v1147 z := by
  rw [structural_row, Circuit.Affines.a1147]
  norm_num [eliminatedIndex, gradient]

theorem e8_2 (z : Root.Vector) : structuralBlock z 8 2 = v1147 z := by
  rw [structural_row, Circuit.Affines.a1147]
  norm_num [eliminatedIndex, gradient]

theorem e8_3 (z : Root.Vector) : structuralBlock z 8 3 = v1147 z := by
  rw [structural_row, Circuit.Affines.a1147]
  norm_num [eliminatedIndex, gradient]

theorem e8_4 (z : Root.Vector) : structuralBlock z 8 4 = v1147 z := by
  rw [structural_row, Circuit.Affines.a1147]
  norm_num [eliminatedIndex, gradient]

theorem e8_5 (z : Root.Vector) : structuralBlock z 8 5 = v1147 z := by
  rw [structural_row, Circuit.Affines.a1147]
  norm_num [eliminatedIndex, gradient]

theorem e8_6 (z : Root.Vector) : structuralBlock z 8 6 = v1147 z := by
  rw [structural_row, Circuit.Affines.a1147]
  norm_num [eliminatedIndex, gradient]

theorem e8_7 (z : Root.Vector) : structuralBlock z 8 7 = v1147 z := by
  rw [structural_row, Circuit.Affines.a1147]
  norm_num [eliminatedIndex, gradient]

theorem e8_8 (z : Root.Vector) : structuralBlock z 8 8 = v1147 z := by
  rw [structural_row, Circuit.Affines.a1147]
  norm_num [eliminatedIndex, gradient]

theorem e8_9 (z : Root.Vector) : structuralBlock z 8 9 = v1147 z := by
  rw [structural_row, Circuit.Affines.a1147]
  norm_num [eliminatedIndex, gradient]

theorem e8_10 (z : Root.Vector) : structuralBlock z 8 10 = v1147 z := by
  rw [structural_row, Circuit.Affines.a1147]
  norm_num [eliminatedIndex, gradient]

theorem e8_11 (z : Root.Vector) : structuralBlock z 8 11 = v1147 z := by
  rw [structural_row, Circuit.Affines.a1147]
  norm_num [eliminatedIndex, gradient]

theorem e8_12 (z : Root.Vector) : structuralBlock z 8 12 = v1147 z := by
  rw [structural_row, Circuit.Affines.a1147]
  norm_num [eliminatedIndex, gradient]

theorem e8_13 (z : Root.Vector) : structuralBlock z 8 13 = v1147 z := by
  rw [structural_row, Circuit.Affines.a1147]
  norm_num [eliminatedIndex, gradient]

theorem e8_14 (z : Root.Vector) : structuralBlock z 8 14 = v1147 z := by
  rw [structural_row, Circuit.Affines.a1147]
  norm_num [eliminatedIndex, gradient]

theorem e8_15 (z : Root.Vector) : structuralBlock z 8 15 = v1147 z := by
  rw [structural_row, Circuit.Affines.a1147]
  norm_num [eliminatedIndex, gradient]

theorem row8 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 8 j = ((![v1143 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z, v1147 z] : Fin 16 → ℝ) j) := by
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

end DiskCovering.N27.Upper.StressChart.StructuralRows
