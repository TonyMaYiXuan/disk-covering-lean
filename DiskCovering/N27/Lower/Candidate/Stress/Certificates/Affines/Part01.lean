module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Part00

@[expose] public section

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1240 v1241 v1242 v1243 v1244 v1245 v1249 v1250 v1251 v1253 v1254 v1255 v1256 v1257 v1258 v1259 v1260 v1261 v1262 v1263 v1264 v1265 v1266 v1267)
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap)

theorem a1240 (z : Root.Vector) : v1240 z = 0 := by
  simp only [v1240, a1231, a1208]
  ring

theorem a1241 (z : Root.Vector) : v1241 z = (2 : ℝ) * chartMap z 0 + (-2 : ℝ) * chartMap z 9 := by
  simp only [v1241, a1231, a1216]
  ring

theorem a1242 (z : Root.Vector) : v1242 z = (6 : ℝ) * chartMap z 1 + (-6 : ℝ) * chartMap z 10 := by
  simp only [v1242, a1231, a1218]
  ring

theorem a1243 (z : Root.Vector) : v1243 z = (-2 : ℝ) * chartMap z 2 + (2 : ℝ) * chartMap z 16 := by
  simp only [v1243, a10, a1009]
  ring

theorem a1244 (z : Root.Vector) : v1244 z = (-2 : ℝ) * chartMap z 2 + (2 : ℝ) * chartMap z 16 := by
  simp only [v1244, a133, a1243]
  ring

theorem a1245 (z : Root.Vector) : v1245 z = (-2 : ℝ) * chartMap z 2 + (2 : ℝ) * chartMap z 16 := by
  simp only [v1245, a1244, a1208]
  ring

theorem a1249 (z : Root.Vector) : v1249 z = 0 := by
  simp only [v1249, a10, a1021]
  ring

theorem a1250 (z : Root.Vector) : v1250 z = 0 := by
  simp only [v1250, a133, a1249]
  ring

theorem a1251 (z : Root.Vector) : v1251 z = (-2 : ℝ) * chartMap z 0 + (2 : ℝ) * chartMap z 9 := by
  simp only [v1251, a1250, a1204]
  ring

theorem a1253 (z : Root.Vector) : v1253 z = (2 : ℝ) * chartMap z 2 + (-2 : ℝ) * chartMap z 18 := by
  simp only [v1253, a10, a1024]
  ring

theorem a1254 (z : Root.Vector) : v1254 z = (2 : ℝ) * chartMap z 2 + (-2 : ℝ) * chartMap z 18 := by
  simp only [v1254, a133, a1253]
  ring

theorem a1255 (z : Root.Vector) : v1255 z = (2 : ℝ) * chartMap z 2 + (-2 : ℝ) * chartMap z 18 := by
  simp only [v1255, a1254, a1208]
  ring

theorem a1256 (z : Root.Vector) : v1256 z = (6 : ℝ) * chartMap z 3 + (-6 : ℝ) * chartMap z 19 := by
  simp only [v1256, a10, a1027]
  ring

theorem a1257 (z : Root.Vector) : v1257 z = (6 : ℝ) * chartMap z 3 + (-6 : ℝ) * chartMap z 19 := by
  simp only [v1257, a133, a1256]
  ring

theorem a1258 (z : Root.Vector) : v1258 z = (6 : ℝ) * chartMap z 3 + (-6 : ℝ) * chartMap z 19 := by
  simp only [v1258, a1257, a1208]
  ring

theorem a1259 (z : Root.Vector) : v1259 z = 0 := by
  simp only [v1259, a1250, a1208]
  ring

theorem a1260 (z : Root.Vector) : v1260 z = (2 : ℝ) * chartMap z 0 + (-2 : ℝ) * chartMap z 9 := by
  simp only [v1260, a1250, a1216]
  ring

theorem a1261 (z : Root.Vector) : v1261 z = (6 : ℝ) * chartMap z 1 + (-6 : ℝ) * chartMap z 10 := by
  simp only [v1261, a1250, a1218]
  ring

theorem a1262 (z : Root.Vector) : v1262 z = (-2 : ℝ) * chartMap z 2 + (2 : ℝ) * chartMap z 18 := by
  simp only [v1262, a10, a1030]
  ring

theorem a1263 (z : Root.Vector) : v1263 z = (-2 : ℝ) * chartMap z 2 + (2 : ℝ) * chartMap z 18 := by
  simp only [v1263, a133, a1262]
  ring

theorem a1264 (z : Root.Vector) : v1264 z = (-2 : ℝ) * chartMap z 2 + (2 : ℝ) * chartMap z 18 := by
  simp only [v1264, a1263, a1208]
  ring

theorem a1265 (z : Root.Vector) : v1265 z = (-6 : ℝ) * chartMap z 3 + (6 : ℝ) * chartMap z 19 := by
  simp only [v1265, a10, a1033]
  ring

theorem a1266 (z : Root.Vector) : v1266 z = (-6 : ℝ) * chartMap z 3 + (6 : ℝ) * chartMap z 19 := by
  simp only [v1266, a133, a1265]
  ring

theorem a1267 (z : Root.Vector) : v1267 z = (-6 : ℝ) * chartMap z 3 + (6 : ℝ) * chartMap z 19 := by
  simp only [v1267, a1266, a1208]
  ring

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Upper.StressChart.Circuit
end
