module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.StructuralRows

open Circuit
open scoped Matrix BigOperators

private theorem structural_row (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 6 j = gradient (chartMap z) 10 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e6_0 (z : Root.Vector) : structuralBlock z 6 0 = v1127 z := by
  rw [structural_row, Circuit.Affines.a1127]
  norm_num [eliminatedIndex, gradient]

theorem e6_1 (z : Root.Vector) : structuralBlock z 6 1 = v1127 z := by
  rw [structural_row, Circuit.Affines.a1127]
  norm_num [eliminatedIndex, gradient]

theorem e6_2 (z : Root.Vector) : structuralBlock z 6 2 = v1127 z := by
  rw [structural_row, Circuit.Affines.a1127]
  norm_num [eliminatedIndex, gradient]

theorem e6_3 (z : Root.Vector) : structuralBlock z 6 3 = v1127 z := by
  rw [structural_row, Circuit.Affines.a1127]
  norm_num [eliminatedIndex, gradient]

theorem e6_4 (z : Root.Vector) : structuralBlock z 6 4 = v1127 z := by
  rw [structural_row, Circuit.Affines.a1127]
  norm_num [eliminatedIndex, gradient]

theorem e6_5 (z : Root.Vector) : structuralBlock z 6 5 = v1127 z := by
  rw [structural_row, Circuit.Affines.a1127]
  norm_num [eliminatedIndex, gradient]

theorem e6_6 (z : Root.Vector) : structuralBlock z 6 6 = v1127 z := by
  rw [structural_row, Circuit.Affines.a1127]
  norm_num [eliminatedIndex, gradient]

theorem e6_7 (z : Root.Vector) : structuralBlock z 6 7 = v1127 z := by
  rw [structural_row, Circuit.Affines.a1127]
  norm_num [eliminatedIndex, gradient]

theorem e6_8 (z : Root.Vector) : structuralBlock z 6 8 = v1127 z := by
  rw [structural_row, Circuit.Affines.a1127]
  norm_num [eliminatedIndex, gradient]

theorem e6_9 (z : Root.Vector) : structuralBlock z 6 9 = v1127 z := by
  rw [structural_row, Circuit.Affines.a1127]
  norm_num [eliminatedIndex, gradient]

theorem e6_10 (z : Root.Vector) : structuralBlock z 6 10 = v1127 z := by
  rw [structural_row, Circuit.Affines.a1127]
  norm_num [eliminatedIndex, gradient]

theorem e6_11 (z : Root.Vector) : structuralBlock z 6 11 = v1129 z := by
  rw [structural_row, Circuit.Affines.a1129]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e6_12 (z : Root.Vector) : structuralBlock z 6 12 = v1127 z := by
  rw [structural_row, Circuit.Affines.a1127]
  norm_num [eliminatedIndex, gradient]

theorem e6_13 (z : Root.Vector) : structuralBlock z 6 13 = v1127 z := by
  rw [structural_row, Circuit.Affines.a1127]
  norm_num [eliminatedIndex, gradient]

theorem e6_14 (z : Root.Vector) : structuralBlock z 6 14 = v1127 z := by
  rw [structural_row, Circuit.Affines.a1127]
  norm_num [eliminatedIndex, gradient]

theorem e6_15 (z : Root.Vector) : structuralBlock z 6 15 = v1127 z := by
  rw [structural_row, Circuit.Affines.a1127]
  norm_num [eliminatedIndex, gradient]

theorem row6 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 6 j = ((![v1127 z, v1127 z, v1127 z, v1127 z, v1127 z, v1127 z, v1127 z, v1127 z, v1127 z, v1127 z, v1127 z, v1129 z, v1127 z, v1127 z, v1127 z, v1127 z] : Fin 16 → ℝ) j) := by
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

end DiskCovering.N27.Upper.StressChart.StructuralRows
