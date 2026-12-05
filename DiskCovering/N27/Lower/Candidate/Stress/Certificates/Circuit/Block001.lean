module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Block000

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

noncomputable def v23 (z : Root.Vector) : ℝ := v10 z + v22 z

noncomputable def v24 (z : Root.Vector) : ℝ := (v16 z)⁻¹

noncomputable def v25 (z : Root.Vector) : ℝ := v23 z * v24 z

noncomputable def v26 (z : Root.Vector) : ℝ := -(v14 z)

noncomputable def v27 (z : Root.Vector) : ℝ := v10 z + v26 z

noncomputable def v28 (z : Root.Vector) : ℝ := (v15 z)⁻¹

noncomputable def v29 (z : Root.Vector) : ℝ := v27 z * v28 z

noncomputable def v30 (z : Root.Vector) : ℝ := v25 z + v29 z

noncomputable def v31 (z : Root.Vector) : ℝ := -(v10 z)

noncomputable def v32 (z : Root.Vector) : ℝ := v20 z + v31 z

noncomputable def v33 (z : Root.Vector) : ℝ := v32 z * v24 z

noncomputable def v34 (z : Root.Vector) : ℝ := v16 z * v1 z

noncomputable def v35 (z : Root.Vector) : ℝ := v34 z * v28 z

noncomputable def v36 (z : Root.Vector) : ℝ := v33 z + v35 z

noncomputable def v37 (z : Root.Vector) : ℝ := -(v30 z)

noncomputable def v38 (z : Root.Vector) : ℝ := v22 z + v37 z

noncomputable def v39 (z : Root.Vector) : ℝ := v12 z * v36 z

noncomputable def v40 (z : Root.Vector) : ℝ := v38 z + v39 z

noncomputable def v41 (z : Root.Vector) : ℝ := v12 z * v3 z

noncomputable def v42 (z : Root.Vector) : ℝ := v41 z * v3 z

noncomputable def v43 (z : Root.Vector) : ℝ := -(v42 z)

noncomputable def v44 (z : Root.Vector) : ℝ := v10 z + v43 z

noncomputable def v45 (z : Root.Vector) : ℝ := v10 z + v42 z

noncomputable def v46 (z : Root.Vector) : ℝ := (v45 z)⁻¹

end DiskCovering.N27.Upper.StressChart.Circuit
