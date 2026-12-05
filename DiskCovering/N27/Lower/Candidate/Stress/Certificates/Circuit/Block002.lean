module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Block001

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

noncomputable def v47 (z : Root.Vector) : ℝ := v44 z * v46 z

noncomputable def v48 (z : Root.Vector) : ℝ := v16 z * v3 z

noncomputable def v49 (z : Root.Vector) : ℝ := v48 z * v46 z

noncomputable def v50 (z : Root.Vector) : ℝ := v12 z * v2 z

noncomputable def v51 (z : Root.Vector) : ℝ := v50 z * v2 z

noncomputable def v52 (z : Root.Vector) : ℝ := -(v51 z)

noncomputable def v53 (z : Root.Vector) : ℝ := v10 z + v52 z

noncomputable def v54 (z : Root.Vector) : ℝ := v10 z + v51 z

noncomputable def v55 (z : Root.Vector) : ℝ := (v54 z)⁻¹

noncomputable def v56 (z : Root.Vector) : ℝ := v53 z * v55 z

noncomputable def v57 (z : Root.Vector) : ℝ := v16 z * v2 z

noncomputable def v58 (z : Root.Vector) : ℝ := v57 z * v55 z

noncomputable def v59 (z : Root.Vector) : ℝ := v21 z + v56 z

noncomputable def v60 (z : Root.Vector) : ℝ := v4 z * v47 z

noncomputable def v61 (z : Root.Vector) : ℝ := v10 z + v60 z

noncomputable def v62 (z : Root.Vector) : ℝ := v4 z * v49 z

noncomputable def v63 (z : Root.Vector) : ℝ := v61 z * v61 z

noncomputable def v64 (z : Root.Vector) : ℝ := v12 z * v62 z

noncomputable def v65 (z : Root.Vector) : ℝ := v64 z * v62 z

noncomputable def v66 (z : Root.Vector) : ℝ := v63 z + v65 z

noncomputable def v67 (z : Root.Vector) : ℝ := v16 z * v61 z

noncomputable def v68 (z : Root.Vector) : ℝ := v67 z * v61 z

noncomputable def v69 (z : Root.Vector) : ℝ := (v66 z)⁻¹

noncomputable def v70 (z : Root.Vector) : ℝ := v68 z * v69 z

end DiskCovering.N27.Upper.StressChart.Circuit
