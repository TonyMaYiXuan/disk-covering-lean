module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block007

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.Affines

theorem a896 (z : Root.Vector) : v896 z = (-2 : ℝ) * chartMap z 20 := by
  simp only [v896, a884, a761]
  ring

theorem a897 (z : Root.Vector) : v897 z = chartMap z 14 := by
  simp only [v897, a10, a130]
  ring

theorem a898 (z : Root.Vector) : v898 z = chartMap z 14 := by
  simp only [v898, a133, a897]
  ring

theorem a899 (z : Root.Vector) : v899 z = ((1 / 2) : ℝ) * chartMap z 5 := by
  simp only [v899, a863, a84]

theorem a900 (z : Root.Vector) : v900 z = ((1 / 2) : ℝ) * chartMap z 5 + chartMap z 14 := by
  simp only [v900, a898, a899]
  ring

theorem a901 (z : Root.Vector) : v901 z = ((-1 / 2) : ℝ) * chartMap z 5 := by
  simp only [v901, a860, a84]

theorem a902 (z : Root.Vector) : v902 z = ((-1 / 2) : ℝ) * chartMap z 5 := by
  simp only [v902, a133, a901]
  ring

theorem a903 (z : Root.Vector) : v903 z = 0 := by
  simp only [v903, a133, a900]
  ring

theorem a904 (z : Root.Vector) : v904 z = 0 := by
  simp only [v904, a133, a902]
  ring

theorem a905 (z : Root.Vector) : v905 z = 0 := by
  simp only [v905, a903, a904]
  ring

theorem a906 (z : Root.Vector) : v906 z = 0 := by
  simp only [v906, a905, a212]
  ring

theorem a907 (z : Root.Vector) : v907 z = ((1 / 2) : ℝ) * chartMap z 5 + chartMap z 14 := by
  simp only [v907, a10, a900]
  ring

theorem a908 (z : Root.Vector) : v908 z = ((3 / 2) : ℝ) * chartMap z 5 := by
  simp only [v908, a874, a902]
  ring

theorem a909 (z : Root.Vector) : v909 z = (2 : ℝ) * chartMap z 5 + chartMap z 14 := by
  simp only [v909, a907, a908]
  ring

theorem a910 (z : Root.Vector) : v910 z = (2 : ℝ) * chartMap z 5 + chartMap z 14 := by
  simp only [v910, a909, a212]
  ring

theorem a911 (z : Root.Vector) : v911 z = chartMap z 5 + (2 : ℝ) * chartMap z 14 := by
  simp only [v911, a16, a900]
  ring

theorem a912 (z : Root.Vector) : v912 z = chartMap z 5 + (2 : ℝ) * chartMap z 14 := by
  simp only [v912, a911, a904]
  ring

theorem a913 (z : Root.Vector) : v913 z = chartMap z 5 + (2 : ℝ) * chartMap z 14 := by
  simp only [v913, a912, a212]
  ring

theorem a914 (z : Root.Vector) : v914 z = (-2 : ℝ) * chartMap z 20 := by
  simp only [v914, a905, a761]
  ring

theorem a915 (z : Root.Vector) : v915 z = (-1 : ℝ) * chartMap z 8 + chartMap z 14 := by
  simp only [v915, a898, a844]
  ring

theorem a916 (z : Root.Vector) : v916 z = 0 := by
  simp only [v916, a133, a915]
  ring

theorem a917 (z : Root.Vector) : v917 z = 0 := by
  simp only [v917, a133]
  ring

theorem a918 (z : Root.Vector) : v918 z = 0 := by
  simp only [v918, a916, a917]
  ring

theorem a919 (z : Root.Vector) : v919 z = 0 := by
  simp only [v919, a918, a212]
  ring

end DiskCovering.N27.Upper.StressChart.Circuit.Affines
