module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Block020
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.GradientRows

open Circuit
open scoped Matrix BigOperators

theorem e5_0 (z : Root.Vector) : gradient (chartMap z) 5 0 = v849 z := by
  rw [Circuit.Affines.a849]
  norm_num [gradient]

theorem e5_1 (z : Root.Vector) : gradient (chartMap z) 5 1 = v849 z := by
  rw [Circuit.Affines.a849]
  norm_num [gradient]

theorem e5_2 (z : Root.Vector) : gradient (chartMap z) 5 2 = v849 z := by
  rw [Circuit.Affines.a849]
  norm_num [gradient]

theorem e5_3 (z : Root.Vector) : gradient (chartMap z) 5 3 = v849 z := by
  rw [Circuit.Affines.a849]
  norm_num [gradient]

theorem e5_4 (z : Root.Vector) : gradient (chartMap z) 5 4 = v849 z := by
  rw [Circuit.Affines.a849]
  norm_num [gradient]

theorem e5_5 (z : Root.Vector) : gradient (chartMap z) 5 5 = v849 z := by
  rw [Circuit.Affines.a849]
  norm_num [gradient]

theorem e5_6 (z : Root.Vector) : gradient (chartMap z) 5 6 = v849 z := by
  rw [Circuit.Affines.a849]
  norm_num [gradient]

theorem e5_7 (z : Root.Vector) : gradient (chartMap z) 5 7 = v849 z := by
  rw [Circuit.Affines.a849]
  norm_num [gradient]

theorem e5_8 (z : Root.Vector) : gradient (chartMap z) 5 8 = v852 z := by
  rw [Circuit.Affines.a852]
  norm_num [gradient]
  ring

theorem e5_9 (z : Root.Vector) : gradient (chartMap z) 5 9 = v849 z := by
  rw [Circuit.Affines.a849]
  norm_num [gradient]

theorem e5_10 (z : Root.Vector) : gradient (chartMap z) 5 10 = v849 z := by
  rw [Circuit.Affines.a849]
  norm_num [gradient]

theorem e5_11 (z : Root.Vector) : gradient (chartMap z) 5 11 = v855 z := by
  rw [Circuit.Affines.a855]
  norm_num [gradient]
  ring

theorem e5_12 (z : Root.Vector) : gradient (chartMap z) 5 12 = v858 z := by
  rw [Circuit.Affines.a858]
  norm_num [gradient]

theorem e5_13 (z : Root.Vector) : gradient (chartMap z) 5 13 = v849 z := by
  rw [Circuit.Affines.a849]
  norm_num [gradient]

theorem e5_14 (z : Root.Vector) : gradient (chartMap z) 5 14 = v849 z := by
  rw [Circuit.Affines.a849]
  norm_num [gradient]

theorem e5_15 (z : Root.Vector) : gradient (chartMap z) 5 15 = v849 z := by
  rw [Circuit.Affines.a849]
  norm_num [gradient]

theorem e5_16 (z : Root.Vector) : gradient (chartMap z) 5 16 = v849 z := by
  rw [Circuit.Affines.a849]
  norm_num [gradient]

theorem e5_17 (z : Root.Vector) : gradient (chartMap z) 5 17 = v849 z := by
  rw [Circuit.Affines.a849]
  norm_num [gradient]

theorem e5_18 (z : Root.Vector) : gradient (chartMap z) 5 18 = v849 z := by
  rw [Circuit.Affines.a849]
  norm_num [gradient]

theorem e5_19 (z : Root.Vector) : gradient (chartMap z) 5 19 = v849 z := by
  rw [Circuit.Affines.a849]
  norm_num [gradient]

theorem e5_20 (z : Root.Vector) : gradient (chartMap z) 5 20 = v859 z := by
  rw [Circuit.Affines.a859]
  norm_num [gradient]

theorem row5 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 5 j = ((![v849 z, v849 z, v849 z, v849 z, v849 z, v849 z, v849 z, v849 z, v852 z, v849 z, v849 z, v855 z, v858 z, v849 z, v849 z, v849 z, v849 z, v849 z, v849 z, v849 z, v859 z] : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e5_0 z
  · exact e5_1 z
  · exact e5_2 z
  · exact e5_3 z
  · exact e5_4 z
  · exact e5_5 z
  · exact e5_6 z
  · exact e5_7 z
  · exact e5_8 z
  · exact e5_9 z
  · exact e5_10 z
  · exact e5_11 z
  · exact e5_12 z
  · exact e5_13 z
  · exact e5_14 z
  · exact e5_15 z
  · exact e5_16 z
  · exact e5_17 z
  · exact e5_18 z
  · exact e5_19 z
  · exact e5_20 z

end DiskCovering.N27.Upper.StressChart.GradientRows
