module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.StructuralRows

open Circuit
open scoped Matrix BigOperators

private theorem structural_row (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 3 j = gradient (chartMap z) 7 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e3_0 (z : Root.Vector) : structuralBlock z 3 0 = v1101 z := by
  rw [structural_row, Circuit.Affines.a1101]
  norm_num [eliminatedIndex, gradient]

theorem e3_1 (z : Root.Vector) : structuralBlock z 3 1 = v1101 z := by
  rw [structural_row, Circuit.Affines.a1101]
  norm_num [eliminatedIndex, gradient]

theorem e3_2 (z : Root.Vector) : structuralBlock z 3 2 = v1101 z := by
  rw [structural_row, Circuit.Affines.a1101]
  norm_num [eliminatedIndex, gradient]

theorem e3_3 (z : Root.Vector) : structuralBlock z 3 3 = v1101 z := by
  rw [structural_row, Circuit.Affines.a1101]
  norm_num [eliminatedIndex, gradient]

theorem e3_4 (z : Root.Vector) : structuralBlock z 3 4 = v1105 z := by
  rw [structural_row, Circuit.Affines.a1105]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e3_5 (z : Root.Vector) : structuralBlock z 3 5 = v1101 z := by
  rw [structural_row, Circuit.Affines.a1101]
  norm_num [eliminatedIndex, gradient]

theorem e3_6 (z : Root.Vector) : structuralBlock z 3 6 = v1101 z := by
  rw [structural_row, Circuit.Affines.a1101]
  norm_num [eliminatedIndex, gradient]

theorem e3_7 (z : Root.Vector) : structuralBlock z 3 7 = v1101 z := by
  rw [structural_row, Circuit.Affines.a1101]
  norm_num [eliminatedIndex, gradient]

theorem e3_8 (z : Root.Vector) : structuralBlock z 3 8 = v1101 z := by
  rw [structural_row, Circuit.Affines.a1101]
  norm_num [eliminatedIndex, gradient]

theorem e3_9 (z : Root.Vector) : structuralBlock z 3 9 = v1107 z := by
  rw [structural_row, Circuit.Affines.a1107]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e3_10 (z : Root.Vector) : structuralBlock z 3 10 = v1101 z := by
  rw [structural_row, Circuit.Affines.a1101]
  norm_num [eliminatedIndex, gradient]

theorem e3_11 (z : Root.Vector) : structuralBlock z 3 11 = v1101 z := by
  rw [structural_row, Circuit.Affines.a1101]
  norm_num [eliminatedIndex, gradient]

theorem e3_12 (z : Root.Vector) : structuralBlock z 3 12 = v1101 z := by
  rw [structural_row, Circuit.Affines.a1101]
  norm_num [eliminatedIndex, gradient]

theorem e3_13 (z : Root.Vector) : structuralBlock z 3 13 = v1101 z := by
  rw [structural_row, Circuit.Affines.a1101]
  norm_num [eliminatedIndex, gradient]

theorem e3_14 (z : Root.Vector) : structuralBlock z 3 14 = v1101 z := by
  rw [structural_row, Circuit.Affines.a1101]
  norm_num [eliminatedIndex, gradient]

theorem e3_15 (z : Root.Vector) : structuralBlock z 3 15 = v1101 z := by
  rw [structural_row, Circuit.Affines.a1101]
  norm_num [eliminatedIndex, gradient]

theorem row3 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 3 j = ((![v1101 z, v1101 z, v1101 z, v1101 z, v1105 z, v1101 z, v1101 z, v1101 z, v1101 z, v1107 z, v1101 z, v1101 z, v1101 z, v1101 z, v1101 z, v1101 z] : Fin 16 → ℝ) j) := by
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

end DiskCovering.N27.Upper.StressChart.StructuralRows
