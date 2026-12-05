module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Block027

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

noncomputable def v663 (z : Root.Vector) : ℝ := v662 z * v96 z

noncomputable def v664 (z : Root.Vector) : ℝ := v362 z * v77 z

noncomputable def v665 (z : Root.Vector) : ℝ := v77 z * v362 z

noncomputable def v666 (z : Root.Vector) : ℝ := v664 z + v665 z

noncomputable def v667 (z : Root.Vector) : ℝ := v656 z * v82 z

noncomputable def v668 (z : Root.Vector) : ℝ := v89 z * v446 z

noncomputable def v669 (z : Root.Vector) : ℝ := v667 z + v668 z

noncomputable def v670 (z : Root.Vector) : ℝ := v666 z + v669 z

noncomputable def v671 (z : Root.Vector) : ℝ := v670 z * v96 z

noncomputable def v672 (z : Root.Vector) : ℝ := v671 z * v96 z

noncomputable def v673 (z : Root.Vector) : ℝ := -(v672 z)

noncomputable def v674 (z : Root.Vector) : ℝ := v92 z * v673 z

noncomputable def v675 (z : Root.Vector) : ℝ := v663 z + v674 z

noncomputable def v676 (z : Root.Vector) : ℝ := v675 z * v77 z

noncomputable def v677 (z : Root.Vector) : ℝ := v97 z * v362 z

noncomputable def v678 (z : Root.Vector) : ℝ := v676 z + v677 z

noncomputable def v679 (z : Root.Vector) : ℝ := -(v358 z)

noncomputable def v680 (z : Root.Vector) : ℝ := v678 z + v679 z

noncomputable def v681 (z : Root.Vector) : ℝ := v386 z * v71 z

noncomputable def v682 (z : Root.Vector) : ℝ := v77 z * v383 z

noncomputable def v683 (z : Root.Vector) : ℝ := v681 z + v682 z

noncomputable def v684 (z : Root.Vector) : ℝ := v12 z * v456 z

noncomputable def v685 (z : Root.Vector) : ℝ := v573 z + v684 z

noncomputable def v686 (z : Root.Vector) : ℝ := v685 z * v78 z

end DiskCovering.N27.Upper.StressChart.Circuit
