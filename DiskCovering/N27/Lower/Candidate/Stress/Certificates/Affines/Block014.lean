module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block013

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.Affines

theorem a1040 (z : Root.Vector) : v1040 z = 0 := by
  simp only [v1040, a1039, a212]
  ring

theorem a1041 (z : Root.Vector) : v1041 z = ((1 / 2) : ℝ) * chartMap z 4 + chartMap z 18 := by
  simp only [v1041, a10, a1035]
  ring

theorem a1042 (z : Root.Vector) : v1042 z = ((3 / 2) : ℝ) * chartMap z 4 + (3 : ℝ) * chartMap z 19 := by
  simp only [v1042, a12, a1036]
  ring

theorem a1043 (z : Root.Vector) : v1043 z = (2 : ℝ) * chartMap z 4 + chartMap z 18 + (3 : ℝ) * chartMap z 19 := by
  simp only [v1043, a1041, a1042]
  ring

theorem a1044 (z : Root.Vector) : v1044 z = (2 : ℝ) * chartMap z 4 + chartMap z 18 + (3 : ℝ) * chartMap z 19 := by
  simp only [v1044, a1043, a212]
  ring

theorem a1045 (z : Root.Vector) : v1045 z = chartMap z 4 + (2 : ℝ) * chartMap z 18 := by
  simp only [v1045, a16, a1035]
  ring

theorem a1046 (z : Root.Vector) : v1046 z = chartMap z 4 + (2 : ℝ) * chartMap z 18 := by
  simp only [v1046, a1045, a1038]
  ring

theorem a1047 (z : Root.Vector) : v1047 z = chartMap z 4 + (2 : ℝ) * chartMap z 18 := by
  simp only [v1047, a1046, a212]
  ring

theorem a1048 (z : Root.Vector) : v1048 z = (3 : ℝ) * chartMap z 4 + (6 : ℝ) * chartMap z 19 := by
  simp only [v1048, a757, a1036]
  ring

theorem a1049 (z : Root.Vector) : v1049 z = (3 : ℝ) * chartMap z 4 + (6 : ℝ) * chartMap z 19 := by
  simp only [v1049, a1037, a1048]
  ring

theorem a1050 (z : Root.Vector) : v1050 z = (3 : ℝ) * chartMap z 4 + (6 : ℝ) * chartMap z 19 := by
  simp only [v1050, a1049, a212]
  ring

theorem a1051 (z : Root.Vector) : v1051 z = (-2 : ℝ) * chartMap z 20 := by
  simp only [v1051, a1039, a761]
  ring

theorem a1052 (z : Root.Vector) : v1052 z = 0 := by
  simp only [v1052, a133, a973]
  ring

theorem a1053 (z : Root.Vector) : v1053 z = 0 := by
  simp only [v1053, a133, a976]
  ring

theorem a1054 (z : Root.Vector) : v1054 z = 0 := by
  simp only [v1054, a1052, a1053]
  ring

theorem a1055 (z : Root.Vector) : v1055 z = 0 := by
  simp only [v1055, a1054, a212]
  ring

theorem a1056 (z : Root.Vector) : v1056 z = (2 : ℝ) * chartMap z 16 := by
  simp only [v1056, a16, a973]

theorem a1057 (z : Root.Vector) : v1057 z = (2 : ℝ) * chartMap z 16 := by
  simp only [v1057, a1056, a1053]
  ring

theorem a1058 (z : Root.Vector) : v1058 z = (2 : ℝ) * chartMap z 16 := by
  simp only [v1058, a1057, a212]
  ring

theorem a1059 (z : Root.Vector) : v1059 z = (6 : ℝ) * chartMap z 17 := by
  simp only [v1059, a757, a976]

theorem a1060 (z : Root.Vector) : v1060 z = (6 : ℝ) * chartMap z 17 := by
  simp only [v1060, a1052, a1059]
  ring

theorem a1061 (z : Root.Vector) : v1061 z = (6 : ℝ) * chartMap z 17 := by
  simp only [v1061, a1060, a212]
  ring

theorem a1062 (z : Root.Vector) : v1062 z = 0 := by
  simp only [v1062, a133, a1012]
  ring

end DiskCovering.N27.Upper.StressChart.Circuit.Affines
