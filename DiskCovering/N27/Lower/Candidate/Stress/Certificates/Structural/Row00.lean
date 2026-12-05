module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.StructuralRows

open Circuit
open scoped Matrix BigOperators

private theorem structural_row (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 0 j = gradient (chartMap z) 2 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e0_0 (z : Root.Vector) : structuralBlock z 0 0 = v1073 z := by
  rw [structural_row, Circuit.Affines.a1073]
  norm_num [eliminatedIndex, gradient]

theorem e0_1 (z : Root.Vector) : structuralBlock z 0 1 = v1075 z := by
  rw [structural_row, Circuit.Affines.a1075]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e0_2 (z : Root.Vector) : structuralBlock z 0 2 = v1077 z := by
  rw [structural_row, Circuit.Affines.a1077]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e0_3 (z : Root.Vector) : structuralBlock z 0 3 = v1073 z := by
  rw [structural_row, Circuit.Affines.a1073]
  norm_num [eliminatedIndex, gradient]

theorem e0_4 (z : Root.Vector) : structuralBlock z 0 4 = v1073 z := by
  rw [structural_row, Circuit.Affines.a1073]
  norm_num [eliminatedIndex, gradient]

theorem e0_5 (z : Root.Vector) : structuralBlock z 0 5 = v1073 z := by
  rw [structural_row, Circuit.Affines.a1073]
  norm_num [eliminatedIndex, gradient]

theorem e0_6 (z : Root.Vector) : structuralBlock z 0 6 = v1079 z := by
  rw [structural_row, Circuit.Affines.a1079]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e0_7 (z : Root.Vector) : structuralBlock z 0 7 = v1077 z := by
  rw [structural_row, Circuit.Affines.a1077]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e0_8 (z : Root.Vector) : structuralBlock z 0 8 = v1073 z := by
  rw [structural_row, Circuit.Affines.a1073]
  norm_num [eliminatedIndex, gradient]

theorem e0_9 (z : Root.Vector) : structuralBlock z 0 9 = v1073 z := by
  rw [structural_row, Circuit.Affines.a1073]
  norm_num [eliminatedIndex, gradient]

theorem e0_10 (z : Root.Vector) : structuralBlock z 0 10 = v1073 z := by
  rw [structural_row, Circuit.Affines.a1073]
  norm_num [eliminatedIndex, gradient]

theorem e0_11 (z : Root.Vector) : structuralBlock z 0 11 = v1073 z := by
  rw [structural_row, Circuit.Affines.a1073]
  norm_num [eliminatedIndex, gradient]

theorem e0_12 (z : Root.Vector) : structuralBlock z 0 12 = v1073 z := by
  rw [structural_row, Circuit.Affines.a1073]
  norm_num [eliminatedIndex, gradient]

theorem e0_13 (z : Root.Vector) : structuralBlock z 0 13 = v1073 z := by
  rw [structural_row, Circuit.Affines.a1073]
  norm_num [eliminatedIndex, gradient]

theorem e0_14 (z : Root.Vector) : structuralBlock z 0 14 = v1073 z := by
  rw [structural_row, Circuit.Affines.a1073]
  norm_num [eliminatedIndex, gradient]

theorem e0_15 (z : Root.Vector) : structuralBlock z 0 15 = v1073 z := by
  rw [structural_row, Circuit.Affines.a1073]
  norm_num [eliminatedIndex, gradient]

theorem row0 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 0 j = ((![v1073 z, v1075 z, v1077 z, v1073 z, v1073 z, v1073 z, v1079 z, v1077 z, v1073 z, v1073 z, v1073 z, v1073 z, v1073 z, v1073 z, v1073 z, v1073 z] : Fin 16 → ℝ) j) := by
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

end DiskCovering.N27.Upper.StressChart.StructuralRows
