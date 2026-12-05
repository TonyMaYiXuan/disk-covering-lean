module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block006

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.Affines

theorem a873 (z : Root.Vector) : v873 z = ((-1 / 2) : ℝ) * chartMap z 4 + ((1 / 2) : ℝ) * chartMap z 13 := by
  simp only [v873, a735, a865]
  ring

theorem a874 (z : Root.Vector) : v874 z = -3 := by
  simp only [v874]
  norm_num

theorem a875 (z : Root.Vector) : v875 z = ((-3 / 2) : ℝ) * chartMap z 4 + ((3 / 2) : ℝ) * chartMap z 13 := by
  simp only [v875, a874, a865]
  ring

theorem a876 (z : Root.Vector) : v876 z = (-2 : ℝ) * chartMap z 4 + (2 : ℝ) * chartMap z 13 := by
  simp only [v876, a873, a875]
  ring

theorem a877 (z : Root.Vector) : v877 z = (-2 : ℝ) * chartMap z 4 + (2 : ℝ) * chartMap z 13 := by
  simp only [v877, a876, a212]
  ring

theorem a878 (z : Root.Vector) : v878 z = (-2 : ℝ) * chartMap z 20 := by
  simp only [v878, a867, a761]
  ring

theorem a879 (z : Root.Vector) : v879 z = (-1 : ℝ) * chartMap z 6 + ((-1 / 2) : ℝ) * chartMap z 13 := by
  simp only [v879, a862, a763]
  ring

theorem a880 (z : Root.Vector) : v880 z = chartMap z 7 := by
  simp only [v880, a10, a86]
  ring

theorem a881 (z : Root.Vector) : v881 z = chartMap z 7 + ((-1 / 2) : ℝ) * chartMap z 13 := by
  simp only [v881, a862, a880]
  ring

theorem a882 (z : Root.Vector) : v882 z = 0 := by
  simp only [v882, a133, a879]
  ring

theorem a883 (z : Root.Vector) : v883 z = 0 := by
  simp only [v883, a133, a881]
  ring

theorem a884 (z : Root.Vector) : v884 z = 0 := by
  simp only [v884, a882, a883]
  ring

theorem a885 (z : Root.Vector) : v885 z = 0 := by
  simp only [v885, a884, a212]
  ring

theorem a886 (z : Root.Vector) : v886 z = (2 : ℝ) * chartMap z 6 + chartMap z 13 := by
  simp only [v886, a742, a879]
  ring

theorem a887 (z : Root.Vector) : v887 z = (2 : ℝ) * chartMap z 6 + chartMap z 13 := by
  simp only [v887, a886, a883]
  ring

theorem a888 (z : Root.Vector) : v888 z = (2 : ℝ) * chartMap z 6 + chartMap z 13 := by
  simp only [v888, a887, a212]
  ring

theorem a889 (z : Root.Vector) : v889 z = (6 : ℝ) * chartMap z 7 + (-3 : ℝ) * chartMap z 13 := by
  simp only [v889, a757, a881]
  ring

theorem a890 (z : Root.Vector) : v890 z = (6 : ℝ) * chartMap z 7 + (-3 : ℝ) * chartMap z 13 := by
  simp only [v890, a882, a889]
  ring

theorem a891 (z : Root.Vector) : v891 z = (6 : ℝ) * chartMap z 7 + (-3 : ℝ) * chartMap z 13 := by
  simp only [v891, a890, a212]
  ring

theorem a892 (z : Root.Vector) : v892 z = chartMap z 6 + ((1 / 2) : ℝ) * chartMap z 13 := by
  simp only [v892, a735, a879]
  ring

theorem a893 (z : Root.Vector) : v893 z = (-3 : ℝ) * chartMap z 7 + ((3 / 2) : ℝ) * chartMap z 13 := by
  simp only [v893, a874, a881]
  ring

theorem a894 (z : Root.Vector) : v894 z = chartMap z 6 + (-3 : ℝ) * chartMap z 7 + (2 : ℝ) * chartMap z 13 := by
  simp only [v894, a892, a893]
  ring

theorem a895 (z : Root.Vector) : v895 z = chartMap z 6 + (-3 : ℝ) * chartMap z 7 + (2 : ℝ) * chartMap z 13 := by
  simp only [v895, a894, a212]
  ring

end DiskCovering.N27.Upper.StressChart.Circuit.Affines
