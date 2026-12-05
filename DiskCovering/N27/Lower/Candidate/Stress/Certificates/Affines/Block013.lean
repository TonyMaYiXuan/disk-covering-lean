module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block012

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.Affines

theorem a1016 (z : Root.Vector) : v1016 z = (-1 : ℝ) * chartMap z 3 := by
  simp only [v1016, a735, a82]

theorem a1017 (z : Root.Vector) : v1017 z = (-1 : ℝ) * chartMap z 3 + chartMap z 19 := by
  simp only [v1017, a1015, a1016]
  ring

theorem a1018 (z : Root.Vector) : v1018 z = 0 := by
  simp only [v1018, a133, a1013]
  ring

theorem a1019 (z : Root.Vector) : v1019 z = 0 := by
  simp only [v1019, a133, a1017]
  ring

theorem a1020 (z : Root.Vector) : v1020 z = 0 := by
  simp only [v1020, a1018, a1019]
  ring

theorem a1021 (z : Root.Vector) : v1021 z = 0 := by
  simp only [v1021, a1020, a212]
  ring

theorem a1022 (z : Root.Vector) : v1022 z = (2 : ℝ) * chartMap z 2 + (-2 : ℝ) * chartMap z 18 := by
  simp only [v1022, a742, a1013]
  ring

theorem a1023 (z : Root.Vector) : v1023 z = (2 : ℝ) * chartMap z 2 + (-2 : ℝ) * chartMap z 18 := by
  simp only [v1023, a1022, a1019]
  ring

theorem a1024 (z : Root.Vector) : v1024 z = (2 : ℝ) * chartMap z 2 + (-2 : ℝ) * chartMap z 18 := by
  simp only [v1024, a1023, a212]
  ring

theorem a1025 (z : Root.Vector) : v1025 z = (6 : ℝ) * chartMap z 3 + (-6 : ℝ) * chartMap z 19 := by
  simp only [v1025, a748, a1017]
  ring

theorem a1026 (z : Root.Vector) : v1026 z = (6 : ℝ) * chartMap z 3 + (-6 : ℝ) * chartMap z 19 := by
  simp only [v1026, a1018, a1025]
  ring

theorem a1027 (z : Root.Vector) : v1027 z = (6 : ℝ) * chartMap z 3 + (-6 : ℝ) * chartMap z 19 := by
  simp only [v1027, a1026, a212]
  ring

theorem a1028 (z : Root.Vector) : v1028 z = (-2 : ℝ) * chartMap z 2 + (2 : ℝ) * chartMap z 18 := by
  simp only [v1028, a16, a1013]
  ring

theorem a1029 (z : Root.Vector) : v1029 z = (-2 : ℝ) * chartMap z 2 + (2 : ℝ) * chartMap z 18 := by
  simp only [v1029, a1028, a1019]
  ring

theorem a1030 (z : Root.Vector) : v1030 z = (-2 : ℝ) * chartMap z 2 + (2 : ℝ) * chartMap z 18 := by
  simp only [v1030, a1029, a212]
  ring

theorem a1031 (z : Root.Vector) : v1031 z = (-6 : ℝ) * chartMap z 3 + (6 : ℝ) * chartMap z 19 := by
  simp only [v1031, a757, a1017]
  ring

theorem a1032 (z : Root.Vector) : v1032 z = (-6 : ℝ) * chartMap z 3 + (6 : ℝ) * chartMap z 19 := by
  simp only [v1032, a1018, a1031]
  ring

theorem a1033 (z : Root.Vector) : v1033 z = (-6 : ℝ) * chartMap z 3 + (6 : ℝ) * chartMap z 19 := by
  simp only [v1033, a1032, a212]
  ring

theorem a1034 (z : Root.Vector) : v1034 z = (-2 : ℝ) * chartMap z 20 := by
  simp only [v1034, a1020, a761]
  ring

theorem a1035 (z : Root.Vector) : v1035 z = ((1 / 2) : ℝ) * chartMap z 4 + chartMap z 18 := by
  simp only [v1035, a1012, a864]
  ring

theorem a1036 (z : Root.Vector) : v1036 z = ((1 / 2) : ℝ) * chartMap z 4 + chartMap z 19 := by
  simp only [v1036, a1015, a864]
  ring

theorem a1037 (z : Root.Vector) : v1037 z = 0 := by
  simp only [v1037, a133, a1035]
  ring

theorem a1038 (z : Root.Vector) : v1038 z = 0 := by
  simp only [v1038, a133, a1036]
  ring

theorem a1039 (z : Root.Vector) : v1039 z = 0 := by
  simp only [v1039, a1037, a1038]
  ring

end DiskCovering.N27.Upper.StressChart.Circuit.Affines
