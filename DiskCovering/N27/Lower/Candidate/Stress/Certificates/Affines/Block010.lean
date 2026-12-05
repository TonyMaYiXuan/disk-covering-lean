module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block009

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.Affines

theorem a944 (z : Root.Vector) : v944 z = 0 := by
  simp only [v944, a133, a942]
  ring

theorem a945 (z : Root.Vector) : v945 z = 0 := by
  simp only [v945, a133, a943]
  ring

theorem a946 (z : Root.Vector) : v946 z = 0 := by
  simp only [v946, a944, a945]
  ring

theorem a947 (z : Root.Vector) : v947 z = 0 := by
  simp only [v947, a946, a212]
  ring

theorem a948 (z : Root.Vector) : v948 z = (2 : ℝ) * chartMap z 6 + (-1 : ℝ) * chartMap z 15 := by
  simp only [v948, a742, a942]
  ring

theorem a949 (z : Root.Vector) : v949 z = (2 : ℝ) * chartMap z 6 + (-1 : ℝ) * chartMap z 15 := by
  simp only [v949, a948, a945]
  ring

theorem a950 (z : Root.Vector) : v950 z = (2 : ℝ) * chartMap z 6 + (-1 : ℝ) * chartMap z 15 := by
  simp only [v950, a949, a212]
  ring

theorem a951 (z : Root.Vector) : v951 z = (6 : ℝ) * chartMap z 7 + (3 : ℝ) * chartMap z 15 := by
  simp only [v951, a748, a943]
  ring

theorem a952 (z : Root.Vector) : v952 z = (6 : ℝ) * chartMap z 7 + (3 : ℝ) * chartMap z 15 := by
  simp only [v952, a944, a951]
  ring

theorem a953 (z : Root.Vector) : v953 z = (6 : ℝ) * chartMap z 7 + (3 : ℝ) * chartMap z 15 := by
  simp only [v953, a952, a212]
  ring

theorem a954 (z : Root.Vector) : v954 z = (-1 : ℝ) * chartMap z 6 + ((1 / 2) : ℝ) * chartMap z 15 := by
  simp only [v954, a10, a942]
  ring

theorem a955 (z : Root.Vector) : v955 z = (3 : ℝ) * chartMap z 7 + ((3 / 2) : ℝ) * chartMap z 15 := by
  simp only [v955, a874, a943]
  ring

theorem a956 (z : Root.Vector) : v956 z = (-1 : ℝ) * chartMap z 6 + (3 : ℝ) * chartMap z 7 + (2 : ℝ) * chartMap z 15 := by
  simp only [v956, a954, a955]
  ring

theorem a957 (z : Root.Vector) : v957 z = (-1 : ℝ) * chartMap z 6 + (3 : ℝ) * chartMap z 7 + (2 : ℝ) * chartMap z 15 := by
  simp only [v957, a956, a212]
  ring

theorem a958 (z : Root.Vector) : v958 z = (-2 : ℝ) * chartMap z 20 := by
  simp only [v958, a946, a761]
  ring

theorem a959 (z : Root.Vector) : v959 z = 1 + (-1 : ℝ) * chartMap z 0 := by
  simp only [v959, a10, a736]

theorem a960 (z : Root.Vector) : v960 z = (-1 : ℝ) * chartMap z 1 := by
  simp only [v960, a133, a740]
  ring

theorem a961 (z : Root.Vector) : v961 z = -2 + (2 : ℝ) * chartMap z 0 := by
  simp only [v961, a742, a959]
  ring

theorem a962 (z : Root.Vector) : v962 z = 0 := by
  simp only [v962, a133, a960]
  ring

theorem a963 (z : Root.Vector) : v963 z = -2 + (2 : ℝ) * chartMap z 0 := by
  simp only [v963, a961, a962]
  ring

theorem a964 (z : Root.Vector) : v964 z = -2 + (2 : ℝ) * chartMap z 0 := by
  simp only [v964, a963, a212]
  ring

theorem a965 (z : Root.Vector) : v965 z = 0 := by
  simp only [v965, a133, a959]
  ring

theorem a966 (z : Root.Vector) : v966 z = (6 : ℝ) * chartMap z 1 := by
  simp only [v966, a748, a960]
  ring

theorem a967 (z : Root.Vector) : v967 z = (6 : ℝ) * chartMap z 1 := by
  simp only [v967, a965, a966]
  ring

end DiskCovering.N27.Upper.StressChart.Circuit.Affines
