module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.StructuralRows

open Circuit
open scoped Matrix BigOperators

private theorem structural_row (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 14 j = -gradient (chartMap z) 0 (eliminatedIndex j) + gradient (chartMap z) 14 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e14_0 (z : Root.Vector) : structuralBlock z 14 0 = v1232 z := by
  rw [structural_row, Circuit.Affines.a1232]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e14_1 (z : Root.Vector) : structuralBlock z 14 1 = v1236 z := by
  rw [structural_row, Circuit.Affines.a1236]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e14_2 (z : Root.Vector) : structuralBlock z 14 2 = v1239 z := by
  rw [structural_row, Circuit.Affines.a1239]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e14_3 (z : Root.Vector) : structuralBlock z 14 3 = v1240 z := by
  rw [structural_row, Circuit.Affines.a1240]
  norm_num [eliminatedIndex, gradient]

theorem e14_4 (z : Root.Vector) : structuralBlock z 14 4 = v1240 z := by
  rw [structural_row, Circuit.Affines.a1240]
  norm_num [eliminatedIndex, gradient]

theorem e14_5 (z : Root.Vector) : structuralBlock z 14 5 = v1240 z := by
  rw [structural_row, Circuit.Affines.a1240]
  norm_num [eliminatedIndex, gradient]

theorem e14_6 (z : Root.Vector) : structuralBlock z 14 6 = v1241 z := by
  rw [structural_row, Circuit.Affines.a1241]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e14_7 (z : Root.Vector) : structuralBlock z 14 7 = v1242 z := by
  rw [structural_row, Circuit.Affines.a1242]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e14_8 (z : Root.Vector) : structuralBlock z 14 8 = v1240 z := by
  rw [structural_row, Circuit.Affines.a1240]
  norm_num [eliminatedIndex, gradient]

theorem e14_9 (z : Root.Vector) : structuralBlock z 14 9 = v1240 z := by
  rw [structural_row, Circuit.Affines.a1240]
  norm_num [eliminatedIndex, gradient]

theorem e14_10 (z : Root.Vector) : structuralBlock z 14 10 = v1240 z := by
  rw [structural_row, Circuit.Affines.a1240]
  norm_num [eliminatedIndex, gradient]

theorem e14_11 (z : Root.Vector) : structuralBlock z 14 11 = v1240 z := by
  rw [structural_row, Circuit.Affines.a1240]
  norm_num [eliminatedIndex, gradient]

theorem e14_12 (z : Root.Vector) : structuralBlock z 14 12 = v1245 z := by
  rw [structural_row, Circuit.Affines.a1245]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e14_13 (z : Root.Vector) : structuralBlock z 14 13 = v1239 z := by
  rw [structural_row, Circuit.Affines.a1239]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e14_14 (z : Root.Vector) : structuralBlock z 14 14 = v1240 z := by
  rw [structural_row, Circuit.Affines.a1240]
  norm_num [eliminatedIndex, gradient]

theorem e14_15 (z : Root.Vector) : structuralBlock z 14 15 = v1240 z := by
  rw [structural_row, Circuit.Affines.a1240]
  norm_num [eliminatedIndex, gradient]

theorem row14 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 14 j = ((![v1232 z, v1236 z, v1239 z, v1240 z, v1240 z, v1240 z, v1241 z, v1242 z, v1240 z, v1240 z, v1240 z, v1240 z, v1245 z, v1239 z, v1240 z, v1240 z] : Fin 16 → ℝ) j) := by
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

end DiskCovering.N27.Upper.StressChart.StructuralRows
