module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block000

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.Affines

theorem a130 (z : Root.Vector) : v130 z = chartMap z 14 := by
  exact coordinate_14 z

theorem a132 (z : Root.Vector) : v132 z = chartMap z 15 := by
  exact coordinate_15 z

theorem a133 (z : Root.Vector) : v133 z = 0 := by
  simp only [v133]
  norm_num

theorem a212 (z : Root.Vector) : v212 z = 0 := by
  simp only [v212, a133]
  ring

theorem a733 (z : Root.Vector) : v733 z = chartMap z 9 := by
  simp only [v733, a10, a123]
  ring

theorem a734 (z : Root.Vector) : v734 z = chartMap z 9 := by
  simp only [v734, a133, a733]
  ring

theorem a735 (z : Root.Vector) : v735 z = -1 := by
  simp only [v735]
  norm_num

theorem a736 (z : Root.Vector) : v736 z = (-1 : ℝ) * chartMap z 0 := by
  simp only [v736, a735, a61]

theorem a737 (z : Root.Vector) : v737 z = (-1 : ℝ) * chartMap z 0 + chartMap z 9 := by
  simp only [v737, a734, a736]
  ring

theorem a738 (z : Root.Vector) : v738 z = chartMap z 10 := by
  simp only [v738, a10, a127]
  ring

theorem a739 (z : Root.Vector) : v739 z = chartMap z 10 := by
  simp only [v739, a133, a738]
  ring

theorem a740 (z : Root.Vector) : v740 z = (-1 : ℝ) * chartMap z 1 := by
  simp only [v740, a735, a62]

theorem a741 (z : Root.Vector) : v741 z = (-1 : ℝ) * chartMap z 1 + chartMap z 10 := by
  simp only [v741, a739, a740]
  ring

theorem a742 (z : Root.Vector) : v742 z = -2 := by
  simp only [v742]
  norm_num

theorem a743 (z : Root.Vector) : v743 z = (2 : ℝ) * chartMap z 0 + (-2 : ℝ) * chartMap z 9 := by
  simp only [v743, a742, a737]
  ring

theorem a744 (z : Root.Vector) : v744 z = 0 := by
  simp only [v744, a133, a741]
  ring

theorem a745 (z : Root.Vector) : v745 z = (2 : ℝ) * chartMap z 0 + (-2 : ℝ) * chartMap z 9 := by
  simp only [v745, a743, a744]
  ring

theorem a746 (z : Root.Vector) : v746 z = (2 : ℝ) * chartMap z 0 + (-2 : ℝ) * chartMap z 9 := by
  simp only [v746, a745, a212]
  ring

theorem a747 (z : Root.Vector) : v747 z = 0 := by
  simp only [v747, a133, a737]
  ring

theorem a748 (z : Root.Vector) : v748 z = -6 := by
  simp only [v748]
  norm_num

theorem a749 (z : Root.Vector) : v749 z = (6 : ℝ) * chartMap z 1 + (-6 : ℝ) * chartMap z 10 := by
  simp only [v749, a748, a741]
  ring

theorem a750 (z : Root.Vector) : v750 z = (6 : ℝ) * chartMap z 1 + (-6 : ℝ) * chartMap z 10 := by
  simp only [v750, a747, a749]
  ring

theorem a751 (z : Root.Vector) : v751 z = (6 : ℝ) * chartMap z 1 + (-6 : ℝ) * chartMap z 10 := by
  simp only [v751, a750, a212]
  ring

theorem a752 (z : Root.Vector) : v752 z = 0 := by
  simp only [v752, a747, a744]
  ring

end DiskCovering.N27.Upper.StressChart.Circuit.Affines
