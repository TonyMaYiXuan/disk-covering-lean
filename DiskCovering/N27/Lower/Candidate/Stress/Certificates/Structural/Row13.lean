module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.StructuralRows

open Circuit
open scoped Matrix BigOperators

private theorem structural_row (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 13 j = -gradient (chartMap z) 0 (eliminatedIndex j) + gradient (chartMap z) 4 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e13_0 (z : Root.Vector) : structuralBlock z 13 0 = v1205 z := by
  rw [structural_row, Circuit.Affines.a1205]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e13_1 (z : Root.Vector) : structuralBlock z 13 1 = v1209 z := by
  rw [structural_row, Circuit.Affines.a1209]
  norm_num [eliminatedIndex, gradient]

theorem e13_2 (z : Root.Vector) : structuralBlock z 13 2 = v1209 z := by
  rw [structural_row, Circuit.Affines.a1209]
  norm_num [eliminatedIndex, gradient]

theorem e13_3 (z : Root.Vector) : structuralBlock z 13 3 = v1209 z := by
  rw [structural_row, Circuit.Affines.a1209]
  norm_num [eliminatedIndex, gradient]

theorem e13_4 (z : Root.Vector) : structuralBlock z 13 4 = v1215 z := by
  rw [structural_row, Circuit.Affines.a1215]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e13_5 (z : Root.Vector) : structuralBlock z 13 5 = v1209 z := by
  rw [structural_row, Circuit.Affines.a1209]
  norm_num [eliminatedIndex, gradient]

theorem e13_6 (z : Root.Vector) : structuralBlock z 13 6 = v1217 z := by
  rw [structural_row, Circuit.Affines.a1217]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e13_7 (z : Root.Vector) : structuralBlock z 13 7 = v1219 z := by
  rw [structural_row, Circuit.Affines.a1219]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e13_8 (z : Root.Vector) : structuralBlock z 13 8 = v1222 z := by
  rw [structural_row, Circuit.Affines.a1222]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e13_9 (z : Root.Vector) : structuralBlock z 13 9 = v1209 z := by
  rw [structural_row, Circuit.Affines.a1209]
  norm_num [eliminatedIndex, gradient]

theorem e13_10 (z : Root.Vector) : structuralBlock z 13 10 = v1209 z := by
  rw [structural_row, Circuit.Affines.a1209]
  norm_num [eliminatedIndex, gradient]

theorem e13_11 (z : Root.Vector) : structuralBlock z 13 11 = v1209 z := by
  rw [structural_row, Circuit.Affines.a1209]
  norm_num [eliminatedIndex, gradient]

theorem e13_12 (z : Root.Vector) : structuralBlock z 13 12 = v1209 z := by
  rw [structural_row, Circuit.Affines.a1209]
  norm_num [eliminatedIndex, gradient]

theorem e13_13 (z : Root.Vector) : structuralBlock z 13 13 = v1209 z := by
  rw [structural_row, Circuit.Affines.a1209]
  norm_num [eliminatedIndex, gradient]

theorem e13_14 (z : Root.Vector) : structuralBlock z 13 14 = v1209 z := by
  rw [structural_row, Circuit.Affines.a1209]
  norm_num [eliminatedIndex, gradient]

theorem e13_15 (z : Root.Vector) : structuralBlock z 13 15 = v1209 z := by
  rw [structural_row, Circuit.Affines.a1209]
  norm_num [eliminatedIndex, gradient]

theorem row13 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 13 j = ((![v1205 z, v1209 z, v1209 z, v1209 z, v1215 z, v1209 z, v1217 z, v1219 z, v1222 z, v1209 z, v1209 z, v1209 z, v1209 z, v1209 z, v1209 z, v1209 z] : Fin 16 → ℝ) j) := by
  fin_cases j
  · exact e13_0 z
  · exact e13_1 z
  · exact e13_2 z
  · exact e13_3 z
  · exact e13_4 z
  · exact e13_5 z
  · exact e13_6 z
  · exact e13_7 z
  · exact e13_8 z
  · exact e13_9 z
  · exact e13_10 z
  · exact e13_11 z
  · exact e13_12 z
  · exact e13_13 z
  · exact e13_14 z
  · exact e13_15 z

end DiskCovering.N27.Upper.StressChart.StructuralRows
