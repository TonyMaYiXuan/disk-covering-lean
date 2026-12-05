module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block008

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit.Affines

theorem a920 (z : Root.Vector) : v920 z = (2 : ℝ) * chartMap z 8 + (-2 : ℝ) * chartMap z 14 := by
  simp only [v920, a742, a915]
  ring

theorem a921 (z : Root.Vector) : v921 z = (2 : ℝ) * chartMap z 8 + (-2 : ℝ) * chartMap z 14 := by
  simp only [v921, a920, a917]
  ring

theorem a922 (z : Root.Vector) : v922 z = (2 : ℝ) * chartMap z 8 + (-2 : ℝ) * chartMap z 14 := by
  simp only [v922, a921, a212]
  ring

theorem a923 (z : Root.Vector) : v923 z = (-2 : ℝ) * chartMap z 8 + (2 : ℝ) * chartMap z 14 := by
  simp only [v923, a16, a915]
  ring

theorem a924 (z : Root.Vector) : v924 z = (-2 : ℝ) * chartMap z 8 + (2 : ℝ) * chartMap z 14 := by
  simp only [v924, a923, a917]
  ring

theorem a925 (z : Root.Vector) : v925 z = (-2 : ℝ) * chartMap z 8 + (2 : ℝ) * chartMap z 14 := by
  simp only [v925, a924, a212]
  ring

theorem a926 (z : Root.Vector) : v926 z = (-2 : ℝ) * chartMap z 20 := by
  simp only [v926, a918, a761]
  ring

theorem a927 (z : Root.Vector) : v927 z = ((1 / 2) : ℝ) * chartMap z 15 := by
  simp only [v927, a863, a132]

theorem a928 (z : Root.Vector) : v928 z = ((1 / 2) : ℝ) * chartMap z 15 := by
  simp only [v928, a133, a927]
  ring

theorem a929 (z : Root.Vector) : v929 z = ((1 / 2) : ℝ) * chartMap z 5 + ((1 / 2) : ℝ) * chartMap z 15 := by
  simp only [v929, a928, a899]
  ring

theorem a930 (z : Root.Vector) : v930 z = ((-1 / 2) : ℝ) * chartMap z 15 := by
  simp only [v930, a860, a132]

theorem a931 (z : Root.Vector) : v931 z = ((-1 / 2) : ℝ) * chartMap z 15 := by
  simp only [v931, a133, a930]
  ring

theorem a932 (z : Root.Vector) : v932 z = ((-1 / 2) : ℝ) * chartMap z 5 + ((-1 / 2) : ℝ) * chartMap z 15 := by
  simp only [v932, a931, a901]
  ring

theorem a933 (z : Root.Vector) : v933 z = 0 := by
  simp only [v933, a133, a929]
  ring

theorem a934 (z : Root.Vector) : v934 z = 0 := by
  simp only [v934, a133, a932]
  ring

theorem a935 (z : Root.Vector) : v935 z = 0 := by
  simp only [v935, a933, a934]
  ring

theorem a936 (z : Root.Vector) : v936 z = 0 := by
  simp only [v936, a935, a212]
  ring

theorem a937 (z : Root.Vector) : v937 z = ((1 / 2) : ℝ) * chartMap z 5 + ((1 / 2) : ℝ) * chartMap z 15 := by
  simp only [v937, a10, a929]
  ring

theorem a938 (z : Root.Vector) : v938 z = ((3 / 2) : ℝ) * chartMap z 5 + ((3 / 2) : ℝ) * chartMap z 15 := by
  simp only [v938, a874, a932]
  ring

theorem a939 (z : Root.Vector) : v939 z = (2 : ℝ) * chartMap z 5 + (2 : ℝ) * chartMap z 15 := by
  simp only [v939, a937, a938]
  ring

theorem a940 (z : Root.Vector) : v940 z = (2 : ℝ) * chartMap z 5 + (2 : ℝ) * chartMap z 15 := by
  simp only [v940, a939, a212]
  ring

theorem a941 (z : Root.Vector) : v941 z = (-2 : ℝ) * chartMap z 20 := by
  simp only [v941, a935, a761]
  ring

theorem a942 (z : Root.Vector) : v942 z = (-1 : ℝ) * chartMap z 6 + ((1 / 2) : ℝ) * chartMap z 15 := by
  simp only [v942, a928, a763]
  ring

theorem a943 (z : Root.Vector) : v943 z = (-1 : ℝ) * chartMap z 7 + ((-1 / 2) : ℝ) * chartMap z 15 := by
  simp only [v943, a931, a765]
  ring

end DiskCovering.N27.Upper.StressChart.Circuit.Affines
