module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.StructuralRows

open Circuit
open scoped Matrix BigOperators

private theorem structural_row (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 5 j = gradient (chartMap z) 9 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e5_0 (z : Root.Vector) : structuralBlock z 5 0 = v1119 z := by
  rw [structural_row, Circuit.Affines.a1119]
  norm_num [eliminatedIndex, gradient]

theorem e5_1 (z : Root.Vector) : structuralBlock z 5 1 = v1119 z := by
  rw [structural_row, Circuit.Affines.a1119]
  norm_num [eliminatedIndex, gradient]

theorem e5_2 (z : Root.Vector) : structuralBlock z 5 2 = v1119 z := by
  rw [structural_row, Circuit.Affines.a1119]
  norm_num [eliminatedIndex, gradient]

theorem e5_3 (z : Root.Vector) : structuralBlock z 5 3 = v1119 z := by
  rw [structural_row, Circuit.Affines.a1119]
  norm_num [eliminatedIndex, gradient]

theorem e5_4 (z : Root.Vector) : structuralBlock z 5 4 = v1119 z := by
  rw [structural_row, Circuit.Affines.a1119]
  norm_num [eliminatedIndex, gradient]

theorem e5_5 (z : Root.Vector) : structuralBlock z 5 5 = v1121 z := by
  rw [structural_row, Circuit.Affines.a1121]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e5_6 (z : Root.Vector) : structuralBlock z 5 6 = v1119 z := by
  rw [structural_row, Circuit.Affines.a1119]
  norm_num [eliminatedIndex, gradient]

theorem e5_7 (z : Root.Vector) : structuralBlock z 5 7 = v1119 z := by
  rw [structural_row, Circuit.Affines.a1119]
  norm_num [eliminatedIndex, gradient]

theorem e5_8 (z : Root.Vector) : structuralBlock z 5 8 = v1119 z := by
  rw [structural_row, Circuit.Affines.a1119]
  norm_num [eliminatedIndex, gradient]

theorem e5_9 (z : Root.Vector) : structuralBlock z 5 9 = v1119 z := by
  rw [structural_row, Circuit.Affines.a1119]
  norm_num [eliminatedIndex, gradient]

theorem e5_10 (z : Root.Vector) : structuralBlock z 5 10 = v1123 z := by
  rw [structural_row, Circuit.Affines.a1123]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e5_11 (z : Root.Vector) : structuralBlock z 5 11 = v1119 z := by
  rw [structural_row, Circuit.Affines.a1119]
  norm_num [eliminatedIndex, gradient]

theorem e5_12 (z : Root.Vector) : structuralBlock z 5 12 = v1119 z := by
  rw [structural_row, Circuit.Affines.a1119]
  norm_num [eliminatedIndex, gradient]

theorem e5_13 (z : Root.Vector) : structuralBlock z 5 13 = v1119 z := by
  rw [structural_row, Circuit.Affines.a1119]
  norm_num [eliminatedIndex, gradient]

theorem e5_14 (z : Root.Vector) : structuralBlock z 5 14 = v1119 z := by
  rw [structural_row, Circuit.Affines.a1119]
  norm_num [eliminatedIndex, gradient]

theorem e5_15 (z : Root.Vector) : structuralBlock z 5 15 = v1119 z := by
  rw [structural_row, Circuit.Affines.a1119]
  norm_num [eliminatedIndex, gradient]

theorem row5 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 5 j = ((![v1119 z, v1119 z, v1119 z, v1119 z, v1119 z, v1121 z, v1119 z, v1119 z, v1119 z, v1119 z, v1123 z, v1119 z, v1119 z, v1119 z, v1119 z, v1119 z] : Fin 16 → ℝ) j) := by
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

end DiskCovering.N27.Upper.StressChart.StructuralRows
