module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.StructuralRows

open Circuit
open scoped Matrix BigOperators

private theorem structural_row (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 12 j = -gradient (chartMap z) 1 (eliminatedIndex j) + gradient (chartMap z) 3 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e12_0 (z : Root.Vector) : structuralBlock z 12 0 = v1177 z := by
  rw [structural_row, Circuit.Affines.a1177]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e12_1 (z : Root.Vector) : structuralBlock z 12 1 = v1183 z := by
  rw [structural_row, Circuit.Affines.a1183]
  norm_num [eliminatedIndex, gradient]

theorem e12_2 (z : Root.Vector) : structuralBlock z 12 2 = v1183 z := by
  rw [structural_row, Circuit.Affines.a1183]
  norm_num [eliminatedIndex, gradient]

theorem e12_3 (z : Root.Vector) : structuralBlock z 12 3 = v1183 z := by
  rw [structural_row, Circuit.Affines.a1183]
  norm_num [eliminatedIndex, gradient]

theorem e12_4 (z : Root.Vector) : structuralBlock z 12 4 = v1187 z := by
  rw [structural_row, Circuit.Affines.a1187]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e12_5 (z : Root.Vector) : structuralBlock z 12 5 = v1183 z := by
  rw [structural_row, Circuit.Affines.a1183]
  norm_num [eliminatedIndex, gradient]

theorem e12_6 (z : Root.Vector) : structuralBlock z 12 6 = v1189 z := by
  rw [structural_row, Circuit.Affines.a1189]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e12_7 (z : Root.Vector) : structuralBlock z 12 7 = v1191 z := by
  rw [structural_row, Circuit.Affines.a1191]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e12_8 (z : Root.Vector) : structuralBlock z 12 8 = v1194 z := by
  rw [structural_row, Circuit.Affines.a1194]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e12_9 (z : Root.Vector) : structuralBlock z 12 9 = v1183 z := by
  rw [structural_row, Circuit.Affines.a1183]
  norm_num [eliminatedIndex, gradient]

theorem e12_10 (z : Root.Vector) : structuralBlock z 12 10 = v1183 z := by
  rw [structural_row, Circuit.Affines.a1183]
  norm_num [eliminatedIndex, gradient]

theorem e12_11 (z : Root.Vector) : structuralBlock z 12 11 = v1183 z := by
  rw [structural_row, Circuit.Affines.a1183]
  norm_num [eliminatedIndex, gradient]

theorem e12_12 (z : Root.Vector) : structuralBlock z 12 12 = v1183 z := by
  rw [structural_row, Circuit.Affines.a1183]
  norm_num [eliminatedIndex, gradient]

theorem e12_13 (z : Root.Vector) : structuralBlock z 12 13 = v1183 z := by
  rw [structural_row, Circuit.Affines.a1183]
  norm_num [eliminatedIndex, gradient]

theorem e12_14 (z : Root.Vector) : structuralBlock z 12 14 = v1183 z := by
  rw [structural_row, Circuit.Affines.a1183]
  norm_num [eliminatedIndex, gradient]

theorem e12_15 (z : Root.Vector) : structuralBlock z 12 15 = v1183 z := by
  rw [structural_row, Circuit.Affines.a1183]
  norm_num [eliminatedIndex, gradient]

theorem row12 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 12 j = ((![v1177 z, v1183 z, v1183 z, v1183 z, v1187 z, v1183 z, v1189 z, v1191 z, v1194 z, v1183 z, v1183 z, v1183 z, v1183 z, v1183 z, v1183 z, v1183 z] : Fin 16 → ℝ) j) := by
  fin_cases j
  · exact e12_0 z
  · exact e12_1 z
  · exact e12_2 z
  · exact e12_3 z
  · exact e12_4 z
  · exact e12_5 z
  · exact e12_6 z
  · exact e12_7 z
  · exact e12_8 z
  · exact e12_9 z
  · exact e12_10 z
  · exact e12_11 z
  · exact e12_12 z
  · exact e12_13 z
  · exact e12_14 z
  · exact e12_15 z

end DiskCovering.N27.Upper.StressChart.StructuralRows
