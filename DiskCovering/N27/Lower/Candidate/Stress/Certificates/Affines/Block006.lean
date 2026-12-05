module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block005

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.Affines

theorem a849 (z : Root.Vector) : v849 z = 0 := by
  simp only [v849, a848, a212]
  ring

theorem a850 (z : Root.Vector) : v850 z = (2 : ℝ) * chartMap z 8 + (-2 : ℝ) * chartMap z 11 := by
  simp only [v850, a742, a845]
  ring

theorem a851 (z : Root.Vector) : v851 z = (2 : ℝ) * chartMap z 8 + (-2 : ℝ) * chartMap z 11 := by
  simp only [v851, a850, a847]
  ring

theorem a852 (z : Root.Vector) : v852 z = (2 : ℝ) * chartMap z 8 + (-2 : ℝ) * chartMap z 11 := by
  simp only [v852, a851, a212]
  ring

theorem a853 (z : Root.Vector) : v853 z = (-2 : ℝ) * chartMap z 8 + (2 : ℝ) * chartMap z 11 := by
  simp only [v853, a16, a845]
  ring

theorem a854 (z : Root.Vector) : v854 z = (-2 : ℝ) * chartMap z 8 + (2 : ℝ) * chartMap z 11 := by
  simp only [v854, a853, a847]
  ring

theorem a855 (z : Root.Vector) : v855 z = (-2 : ℝ) * chartMap z 8 + (2 : ℝ) * chartMap z 11 := by
  simp only [v855, a854, a212]
  ring

theorem a856 (z : Root.Vector) : v856 z = (6 : ℝ) * chartMap z 12 := by
  simp only [v856, a757, a806]

theorem a857 (z : Root.Vector) : v857 z = (6 : ℝ) * chartMap z 12 := by
  simp only [v857, a846, a856]
  ring

theorem a858 (z : Root.Vector) : v858 z = (6 : ℝ) * chartMap z 12 := by
  simp only [v858, a857, a212]
  ring

theorem a859 (z : Root.Vector) : v859 z = (-2 : ℝ) * chartMap z 20 := by
  simp only [v859, a848, a761]
  ring

theorem a860 (z : Root.Vector) : v860 z = (-1 / 2) := by
  simp only [v860]
  norm_num

theorem a861 (z : Root.Vector) : v861 z = ((-1 / 2) : ℝ) * chartMap z 13 := by
  simp only [v861, a860, a128]

theorem a862 (z : Root.Vector) : v862 z = ((-1 / 2) : ℝ) * chartMap z 13 := by
  simp only [v862, a133, a861]
  ring

theorem a863 (z : Root.Vector) : v863 z = (1 / 2) := by
  simp only [v863]
  norm_num

theorem a864 (z : Root.Vector) : v864 z = ((1 / 2) : ℝ) * chartMap z 4 := by
  simp only [v864, a863, a83]

theorem a865 (z : Root.Vector) : v865 z = ((1 / 2) : ℝ) * chartMap z 4 + ((-1 / 2) : ℝ) * chartMap z 13 := by
  simp only [v865, a862, a864]
  ring

theorem a866 (z : Root.Vector) : v866 z = 0 := by
  simp only [v866, a133, a865]
  ring

theorem a867 (z : Root.Vector) : v867 z = 0 := by
  simp only [v867, a866]
  ring

theorem a868 (z : Root.Vector) : v868 z = 0 := by
  simp only [v868, a867, a212]
  ring

theorem a869 (z : Root.Vector) : v869 z = ((1 / 2) : ℝ) * chartMap z 4 + ((-1 / 2) : ℝ) * chartMap z 13 := by
  simp only [v869, a10, a865]
  ring

theorem a870 (z : Root.Vector) : v870 z = ((3 / 2) : ℝ) * chartMap z 4 + ((-3 / 2) : ℝ) * chartMap z 13 := by
  simp only [v870, a12, a865]
  ring

theorem a871 (z : Root.Vector) : v871 z = (2 : ℝ) * chartMap z 4 + (-2 : ℝ) * chartMap z 13 := by
  simp only [v871, a869, a870]
  ring

theorem a872 (z : Root.Vector) : v872 z = (2 : ℝ) * chartMap z 4 + (-2 : ℝ) * chartMap z 13 := by
  simp only [v872, a871, a212]
  ring

end DiskCovering.N27.Upper.StressChart.Circuit.Affines
