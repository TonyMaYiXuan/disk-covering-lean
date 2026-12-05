module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block003

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.Affines

theorem a801 (z : Root.Vector) : v801 z = (-2 : ℝ) * chartMap z 20 := by
  simp only [v801, a790, a761]
  ring

theorem a802 (z : Root.Vector) : v802 z = chartMap z 11 := by
  simp only [v802, a10, a121]
  ring

theorem a803 (z : Root.Vector) : v803 z = chartMap z 11 := by
  simp only [v803, a133, a802]
  ring

theorem a804 (z : Root.Vector) : v804 z = (-1 : ℝ) * chartMap z 0 + chartMap z 11 := by
  simp only [v804, a803, a736]
  ring

theorem a805 (z : Root.Vector) : v805 z = chartMap z 12 := by
  simp only [v805, a10, a125]
  ring

theorem a806 (z : Root.Vector) : v806 z = chartMap z 12 := by
  simp only [v806, a133, a805]
  ring

theorem a807 (z : Root.Vector) : v807 z = (-1 : ℝ) * chartMap z 1 + chartMap z 12 := by
  simp only [v807, a806, a740]
  ring

theorem a808 (z : Root.Vector) : v808 z = (2 : ℝ) * chartMap z 0 + (-2 : ℝ) * chartMap z 11 := by
  simp only [v808, a742, a804]
  ring

theorem a809 (z : Root.Vector) : v809 z = 0 := by
  simp only [v809, a133, a807]
  ring

theorem a810 (z : Root.Vector) : v810 z = (2 : ℝ) * chartMap z 0 + (-2 : ℝ) * chartMap z 11 := by
  simp only [v810, a808, a809]
  ring

theorem a811 (z : Root.Vector) : v811 z = (2 : ℝ) * chartMap z 0 + (-2 : ℝ) * chartMap z 11 := by
  simp only [v811, a810, a212]
  ring

theorem a812 (z : Root.Vector) : v812 z = 0 := by
  simp only [v812, a133, a804]
  ring

theorem a813 (z : Root.Vector) : v813 z = (6 : ℝ) * chartMap z 1 + (-6 : ℝ) * chartMap z 12 := by
  simp only [v813, a748, a807]
  ring

theorem a814 (z : Root.Vector) : v814 z = (6 : ℝ) * chartMap z 1 + (-6 : ℝ) * chartMap z 12 := by
  simp only [v814, a812, a813]
  ring

theorem a815 (z : Root.Vector) : v815 z = (6 : ℝ) * chartMap z 1 + (-6 : ℝ) * chartMap z 12 := by
  simp only [v815, a814, a212]
  ring

theorem a816 (z : Root.Vector) : v816 z = 0 := by
  simp only [v816, a812, a809]
  ring

theorem a817 (z : Root.Vector) : v817 z = 0 := by
  simp only [v817, a816, a212]
  ring

theorem a818 (z : Root.Vector) : v818 z = (-2 : ℝ) * chartMap z 0 + (2 : ℝ) * chartMap z 11 := by
  simp only [v818, a16, a804]
  ring

theorem a819 (z : Root.Vector) : v819 z = (-2 : ℝ) * chartMap z 0 + (2 : ℝ) * chartMap z 11 := by
  simp only [v819, a818, a809]
  ring

theorem a820 (z : Root.Vector) : v820 z = (-2 : ℝ) * chartMap z 0 + (2 : ℝ) * chartMap z 11 := by
  simp only [v820, a819, a212]
  ring

theorem a821 (z : Root.Vector) : v821 z = (-6 : ℝ) * chartMap z 1 + (6 : ℝ) * chartMap z 12 := by
  simp only [v821, a757, a807]
  ring

theorem a822 (z : Root.Vector) : v822 z = (-6 : ℝ) * chartMap z 1 + (6 : ℝ) * chartMap z 12 := by
  simp only [v822, a812, a821]
  ring

theorem a823 (z : Root.Vector) : v823 z = (-6 : ℝ) * chartMap z 1 + (6 : ℝ) * chartMap z 12 := by
  simp only [v823, a822, a212]
  ring

theorem a824 (z : Root.Vector) : v824 z = (-2 : ℝ) * chartMap z 20 := by
  simp only [v824, a816, a761]
  ring

end DiskCovering.N27.Upper.StressChart.Circuit.Affines
