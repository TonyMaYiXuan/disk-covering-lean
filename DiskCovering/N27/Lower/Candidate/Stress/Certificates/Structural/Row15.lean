module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.StructuralRows

open Circuit
open scoped Matrix BigOperators

private theorem structural_row (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 15 j = -gradient (chartMap z) 0 (eliminatedIndex j) + gradient (chartMap z) 15 (eliminatedIndex j) := by
  unfold structuralBlock
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  norm_num [structuralMatrix, Fin.sum_univ_succ, Matrix.cons_val]

theorem e15_0 (z : Root.Vector) : structuralBlock z 15 0 = v1251 z := by
  rw [structural_row, Circuit.Affines.a1251]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e15_1 (z : Root.Vector) : structuralBlock z 15 1 = v1255 z := by
  rw [structural_row, Circuit.Affines.a1255]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e15_2 (z : Root.Vector) : structuralBlock z 15 2 = v1258 z := by
  rw [structural_row, Circuit.Affines.a1258]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e15_3 (z : Root.Vector) : structuralBlock z 15 3 = v1259 z := by
  rw [structural_row, Circuit.Affines.a1259]
  norm_num [eliminatedIndex, gradient]

theorem e15_4 (z : Root.Vector) : structuralBlock z 15 4 = v1259 z := by
  rw [structural_row, Circuit.Affines.a1259]
  norm_num [eliminatedIndex, gradient]

theorem e15_5 (z : Root.Vector) : structuralBlock z 15 5 = v1259 z := by
  rw [structural_row, Circuit.Affines.a1259]
  norm_num [eliminatedIndex, gradient]

theorem e15_6 (z : Root.Vector) : structuralBlock z 15 6 = v1260 z := by
  rw [structural_row, Circuit.Affines.a1260]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e15_7 (z : Root.Vector) : structuralBlock z 15 7 = v1261 z := by
  rw [structural_row, Circuit.Affines.a1261]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e15_8 (z : Root.Vector) : structuralBlock z 15 8 = v1259 z := by
  rw [structural_row, Circuit.Affines.a1259]
  norm_num [eliminatedIndex, gradient]

theorem e15_9 (z : Root.Vector) : structuralBlock z 15 9 = v1259 z := by
  rw [structural_row, Circuit.Affines.a1259]
  norm_num [eliminatedIndex, gradient]

theorem e15_10 (z : Root.Vector) : structuralBlock z 15 10 = v1259 z := by
  rw [structural_row, Circuit.Affines.a1259]
  norm_num [eliminatedIndex, gradient]

theorem e15_11 (z : Root.Vector) : structuralBlock z 15 11 = v1259 z := by
  rw [structural_row, Circuit.Affines.a1259]
  norm_num [eliminatedIndex, gradient]

theorem e15_12 (z : Root.Vector) : structuralBlock z 15 12 = v1259 z := by
  rw [structural_row, Circuit.Affines.a1259]
  norm_num [eliminatedIndex, gradient]

theorem e15_13 (z : Root.Vector) : structuralBlock z 15 13 = v1259 z := by
  rw [structural_row, Circuit.Affines.a1259]
  norm_num [eliminatedIndex, gradient]

theorem e15_14 (z : Root.Vector) : structuralBlock z 15 14 = v1264 z := by
  rw [structural_row, Circuit.Affines.a1264]
  norm_num [eliminatedIndex, gradient]
  ring

theorem e15_15 (z : Root.Vector) : structuralBlock z 15 15 = v1267 z := by
  rw [structural_row, Circuit.Affines.a1267]
  norm_num [eliminatedIndex, gradient]
  ring

theorem row15 (z : Root.Vector) (j : Fin 16) :
    structuralBlock z 15 j = ((![v1251 z, v1255 z, v1258 z, v1259 z, v1259 z, v1259 z, v1260 z, v1261 z, v1259 z, v1259 z, v1259 z, v1259 z, v1259 z, v1259 z, v1264 z, v1267 z] : Fin 16 → ℝ) j) := by
  fin_cases j
  · exact e15_0 z
  · exact e15_1 z
  · exact e15_2 z
  · exact e15_3 z
  · exact e15_4 z
  · exact e15_5 z
  · exact e15_6 z
  · exact e15_7 z
  · exact e15_8 z
  · exact e15_9 z
  · exact e15_10 z
  · exact e15_11 z
  · exact e15_12 z
  · exact e15_13 z
  · exact e15_14 z
  · exact e15_15 z

end DiskCovering.N27.Upper.StressChart.StructuralRows
