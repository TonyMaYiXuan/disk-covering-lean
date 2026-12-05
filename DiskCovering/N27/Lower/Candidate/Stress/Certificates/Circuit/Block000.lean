module

public import DiskCovering.N27.Lower.Candidate.Stress.StressChart

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

noncomputable def v0 (z : Root.Vector) : ℝ := z 0

noncomputable def v1 (z : Root.Vector) : ℝ := z 1

noncomputable def v2 (z : Root.Vector) : ℝ := z 2

noncomputable def v3 (z : Root.Vector) : ℝ := z 3

noncomputable def v4 (z : Root.Vector) : ℝ := z 4

noncomputable def v5 (z : Root.Vector) : ℝ := z 5

noncomputable def v6 (z : Root.Vector) : ℝ := z 6

noncomputable def v7 (z : Root.Vector) : ℝ := z 7

noncomputable def v8 (z : Root.Vector) : ℝ := v0 z * v0 z

noncomputable def v9 (z : Root.Vector) : ℝ := v8 z + v0 z

noncomputable def v10 (_z : Root.Vector) : ℝ := ((1 : ℚ) : ℝ)

noncomputable def v11 (z : Root.Vector) : ℝ := v9 z + v10 z

noncomputable def v12 (_z : Root.Vector) : ℝ := ((3 : ℚ) : ℝ)

noncomputable def v13 (z : Root.Vector) : ℝ := v12 z * v1 z

noncomputable def v14 (z : Root.Vector) : ℝ := v13 z * v1 z

noncomputable def v15 (z : Root.Vector) : ℝ := v10 z + v14 z

noncomputable def v16 (_z : Root.Vector) : ℝ := ((2 : ℚ) : ℝ)

noncomputable def v17 (z : Root.Vector) : ℝ := v0 z + v16 z

noncomputable def v18 (z : Root.Vector) : ℝ := v0 z * v17 z

noncomputable def v19 (z : Root.Vector) : ℝ := (v11 z)⁻¹

noncomputable def v20 (z : Root.Vector) : ℝ := v18 z * v19 z

noncomputable def v21 (z : Root.Vector) : ℝ := v17 z * v19 z

noncomputable def v22 (z : Root.Vector) : ℝ := -(v20 z)

end DiskCovering.N27.Upper.StressChart.Circuit
