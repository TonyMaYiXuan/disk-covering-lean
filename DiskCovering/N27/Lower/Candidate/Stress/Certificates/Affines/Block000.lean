module

public import DiskCovering.N27.Lower.Candidate.Stress.StressDerivatives

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.Affines

theorem a4 (z : Root.Vector) : v4 z = chartMap z 20 := by
  exact coordinate_20 z

theorem a10 (z : Root.Vector) : v10 z = 1 := by
  simp only [v10]
  norm_num

theorem a12 (z : Root.Vector) : v12 z = 3 := by
  simp only [v12]
  norm_num

theorem a16 (z : Root.Vector) : v16 z = 2 := by
  simp only [v16]
  norm_num

theorem a61 (z : Root.Vector) : v61 z = chartMap z 0 := by
  exact coordinate_0 z

theorem a62 (z : Root.Vector) : v62 z = chartMap z 1 := by
  exact coordinate_1 z

theorem a71 (z : Root.Vector) : v71 z = chartMap z 16 := by
  exact coordinate_16 z

theorem a73 (z : Root.Vector) : v73 z = chartMap z 17 := by
  exact coordinate_17 z

theorem a77 (z : Root.Vector) : v77 z = chartMap z 2 := by
  exact coordinate_2 z

theorem a82 (z : Root.Vector) : v82 z = chartMap z 3 := by
  exact coordinate_3 z

theorem a83 (z : Root.Vector) : v83 z = chartMap z 4 := by
  exact coordinate_4 z

theorem a84 (z : Root.Vector) : v84 z = chartMap z 5 := by
  exact coordinate_5 z

theorem a85 (z : Root.Vector) : v85 z = chartMap z 6 := by
  exact coordinate_6 z

theorem a86 (z : Root.Vector) : v86 z = chartMap z 7 := by
  exact coordinate_7 z

theorem a87 (z : Root.Vector) : v87 z = chartMap z 8 := by
  exact coordinate_8 z

theorem a100 (z : Root.Vector) : v100 z = chartMap z 18 := by
  exact coordinate_18 z

theorem a103 (z : Root.Vector) : v103 z = chartMap z 19 := by
  exact coordinate_19 z

theorem a112 (z : Root.Vector) : v112 z = (2 : ℝ) * chartMap z 20 := by
  simp only [v112, a16, a4]

theorem a121 (z : Root.Vector) : v121 z = chartMap z 11 := by
  exact coordinate_11 z

theorem a123 (z : Root.Vector) : v123 z = chartMap z 9 := by
  exact coordinate_9 z

theorem a125 (z : Root.Vector) : v125 z = chartMap z 12 := by
  exact coordinate_12 z

theorem a127 (z : Root.Vector) : v127 z = chartMap z 10 := by
  exact coordinate_10 z

theorem a128 (z : Root.Vector) : v128 z = chartMap z 13 := by
  exact coordinate_13 z

end DiskCovering.N27.Upper.StressChart.Circuit.Affines
