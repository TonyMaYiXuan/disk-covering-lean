module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.StructuralRows

open Circuit
open scoped Matrix BigOperators

private theorem structural_row (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 11 j = gradient (chartMap z) 18 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e11_0 (z : Root.Vector) : structuralBlock z 11 0 = v1169 z := by
  rw [structural_row, Circuit.Affines.a1169]
  norm_num [eliminatedIndex, gradient]

theorem e11_1 (z : Root.Vector) : structuralBlock z 11 1 = v1169 z := by
  rw [structural_row, Circuit.Affines.a1169]
  norm_num [eliminatedIndex, gradient]

theorem e11_2 (z : Root.Vector) : structuralBlock z 11 2 = v1169 z := by
  rw [structural_row, Circuit.Affines.a1169]
  norm_num [eliminatedIndex, gradient]

theorem e11_3 (z : Root.Vector) : structuralBlock z 11 3 = v1169 z := by
  rw [structural_row, Circuit.Affines.a1169]
  norm_num [eliminatedIndex, gradient]

theorem e11_4 (z : Root.Vector) : structuralBlock z 11 4 = v1169 z := by
  rw [structural_row, Circuit.Affines.a1169]
  norm_num [eliminatedIndex, gradient]

theorem e11_5 (z : Root.Vector) : structuralBlock z 11 5 = v1169 z := by
  rw [structural_row, Circuit.Affines.a1169]
  norm_num [eliminatedIndex, gradient]

theorem e11_6 (z : Root.Vector) : structuralBlock z 11 6 = v1169 z := by
  rw [structural_row, Circuit.Affines.a1169]
  norm_num [eliminatedIndex, gradient]

theorem e11_7 (z : Root.Vector) : structuralBlock z 11 7 = v1169 z := by
  rw [structural_row, Circuit.Affines.a1169]
  norm_num [eliminatedIndex, gradient]

theorem e11_8 (z : Root.Vector) : structuralBlock z 11 8 = v1169 z := by
  rw [structural_row, Circuit.Affines.a1169]
  norm_num [eliminatedIndex, gradient]

theorem e11_9 (z : Root.Vector) : structuralBlock z 11 9 = v1169 z := by
  rw [structural_row, Circuit.Affines.a1169]
  norm_num [eliminatedIndex, gradient]

theorem e11_10 (z : Root.Vector) : structuralBlock z 11 10 = v1169 z := by
  rw [structural_row, Circuit.Affines.a1169]
  norm_num [eliminatedIndex, gradient]

theorem e11_11 (z : Root.Vector) : structuralBlock z 11 11 = v1169 z := by
  rw [structural_row, Circuit.Affines.a1169]
  norm_num [eliminatedIndex, gradient]

theorem e11_12 (z : Root.Vector) : structuralBlock z 11 12 = v1169 z := by
  rw [structural_row, Circuit.Affines.a1169]
  norm_num [eliminatedIndex, gradient]

theorem e11_13 (z : Root.Vector) : structuralBlock z 11 13 = v1169 z := by
  rw [structural_row, Circuit.Affines.a1169]
  norm_num [eliminatedIndex, gradient]

theorem e11_14 (z : Root.Vector) : structuralBlock z 11 14 = v1171 z := by
  rw [structural_row, Circuit.Affines.a1171]
  norm_num [eliminatedIndex, gradient]

theorem e11_15 (z : Root.Vector) : structuralBlock z 11 15 = v1173 z := by
  rw [structural_row, Circuit.Affines.a1173]
  norm_num [eliminatedIndex, gradient]

theorem row11 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 11 j = ((![v1169 z, v1169 z, v1169 z, v1169 z, v1169 z, v1169 z, v1169 z, v1169 z, v1169 z, v1169 z, v1169 z, v1169 z, v1169 z, v1169 z, v1171 z, v1173 z] : Fin 16 → ℝ) j) := by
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

end DiskCovering.N27.Upper.StressChart.StructuralRows
