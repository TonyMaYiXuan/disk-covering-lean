module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Block003

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

noncomputable def v94 (z : Root.Vector) : ℝ := v89 z * v82 z

noncomputable def v95 (z : Root.Vector) : ℝ := v93 z + v94 z

noncomputable def v96 (z : Root.Vector) : ℝ := (v95 z)⁻¹

noncomputable def v97 (z : Root.Vector) : ℝ := v92 z * v96 z

noncomputable def v98 (z : Root.Vector) : ℝ := v97 z * v77 z

noncomputable def v99 (z : Root.Vector) : ℝ := -(v71 z)

noncomputable def v100 (z : Root.Vector) : ℝ := v98 z + v99 z

noncomputable def v101 (z : Root.Vector) : ℝ := v97 z * v82 z

noncomputable def v102 (z : Root.Vector) : ℝ := -(v78 z)

noncomputable def v103 (z : Root.Vector) : ℝ := v101 z + v102 z

noncomputable def v104 (z : Root.Vector) : ℝ := v66 z * v95 z

noncomputable def v105 (z : Root.Vector) : ℝ := -(v40 z)

noncomputable def v106 (z : Root.Vector) : ℝ := v105 z * v24 z

noncomputable def v107 (z : Root.Vector) : ℝ := v4 z * v4 z

noncomputable def v108 (z : Root.Vector) : ℝ := v40 z * v40 z

noncomputable def v109 (z : Root.Vector) : ℝ := v108 z + v31 z

noncomputable def v110 (z : Root.Vector) : ℝ := v107 z * v109 z

noncomputable def v111 (z : Root.Vector) : ℝ := v10 z + v110 z

noncomputable def v112 (z : Root.Vector) : ℝ := v16 z * v4 z

noncomputable def v113 (z : Root.Vector) : ℝ := v106 z * v71 z

noncomputable def v114 (z : Root.Vector) : ℝ := v12 z * v106 z

noncomputable def v115 (z : Root.Vector) : ℝ := v114 z * v78 z

noncomputable def v116 (z : Root.Vector) : ℝ := v113 z + v115 z

noncomputable def v117 (z : Root.Vector) : ℝ := v112 z * v116 z

end DiskCovering.N27.Upper.StressChart.Circuit
