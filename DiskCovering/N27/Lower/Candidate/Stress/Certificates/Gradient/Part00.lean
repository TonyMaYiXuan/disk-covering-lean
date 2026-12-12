module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Affines.Part01
public import DiskCovering.N27.Lower.Candidate.Stress.StressGradient
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap gradient)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

theorem e0_0 (z : Root.Vector) : gradient (chartMap z) 0 0 = v746 z := by
  rw [Affines.Upper.StressChart.Circuit.a746]
  norm_num [gradient]
  ring

theorem e0_1 (z : Root.Vector) : gradient (chartMap z) 0 1 = v751 z := by
  rw [Affines.Upper.StressChart.Circuit.a751]
  norm_num [gradient]
  ring

theorem e0_2 (z : Root.Vector) : gradient (chartMap z) 0 2 = v753 z := by
  rw [Affines.Upper.StressChart.Circuit.a753]
  norm_num [gradient]

theorem e0_3 (z : Root.Vector) : gradient (chartMap z) 0 3 = v753 z := by
  rw [Affines.Upper.StressChart.Circuit.a753]
  norm_num [gradient]

theorem e0_4 (z : Root.Vector) : gradient (chartMap z) 0 4 = v753 z := by
  rw [Affines.Upper.StressChart.Circuit.a753]
  norm_num [gradient]

theorem e0_5 (z : Root.Vector) : gradient (chartMap z) 0 5 = v753 z := by
  rw [Affines.Upper.StressChart.Circuit.a753]
  norm_num [gradient]

theorem e0_6 (z : Root.Vector) : gradient (chartMap z) 0 6 = v753 z := by
  rw [Affines.Upper.StressChart.Circuit.a753]
  norm_num [gradient]

theorem e0_7 (z : Root.Vector) : gradient (chartMap z) 0 7 = v753 z := by
  rw [Affines.Upper.StressChart.Circuit.a753]
  norm_num [gradient]

theorem e0_8 (z : Root.Vector) : gradient (chartMap z) 0 8 = v753 z := by
  rw [Affines.Upper.StressChart.Circuit.a753]
  norm_num [gradient]

theorem e0_9 (z : Root.Vector) : gradient (chartMap z) 0 9 = v756 z := by
  rw [Affines.Upper.StressChart.Circuit.a756]
  norm_num [gradient]
  ring

theorem e0_10 (z : Root.Vector) : gradient (chartMap z) 0 10 = v760 z := by
  rw [Affines.Upper.StressChart.Circuit.a760]
  norm_num [gradient]
  ring

theorem e0_11 (z : Root.Vector) : gradient (chartMap z) 0 11 = v753 z := by
  rw [Affines.Upper.StressChart.Circuit.a753]
  norm_num [gradient]

theorem e0_12 (z : Root.Vector) : gradient (chartMap z) 0 12 = v753 z := by
  rw [Affines.Upper.StressChart.Circuit.a753]
  norm_num [gradient]

theorem e0_13 (z : Root.Vector) : gradient (chartMap z) 0 13 = v753 z := by
  rw [Affines.Upper.StressChart.Circuit.a753]
  norm_num [gradient]

theorem e0_14 (z : Root.Vector) : gradient (chartMap z) 0 14 = v753 z := by
  rw [Affines.Upper.StressChart.Circuit.a753]
  norm_num [gradient]

theorem e0_15 (z : Root.Vector) : gradient (chartMap z) 0 15 = v753 z := by
  rw [Affines.Upper.StressChart.Circuit.a753]
  norm_num [gradient]

theorem e0_16 (z : Root.Vector) : gradient (chartMap z) 0 16 = v753 z := by
  rw [Affines.Upper.StressChart.Circuit.a753]
  norm_num [gradient]

theorem e0_17 (z : Root.Vector) : gradient (chartMap z) 0 17 = v753 z := by
  rw [Affines.Upper.StressChart.Circuit.a753]
  norm_num [gradient]

theorem e0_18 (z : Root.Vector) : gradient (chartMap z) 0 18 = v753 z := by
  rw [Affines.Upper.StressChart.Circuit.a753]
  norm_num [gradient]

theorem e0_19 (z : Root.Vector) : gradient (chartMap z) 0 19 = v753 z := by
  rw [Affines.Upper.StressChart.Circuit.a753]
  norm_num [gradient]

theorem e0_20 (z : Root.Vector) : gradient (chartMap z) 0 20 = v762 z := by
  rw [Affines.Upper.StressChart.Circuit.a762]
  norm_num [gradient]

theorem row0 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 0 j = (((Matrix.vecCons (v746 z) (Matrix.vecCons (v751 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v756 z) (Matrix.vecCons (v760 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v753 z) (Matrix.vecCons (v762 z) Matrix.vecEmpty))))))))))))))))))))) : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e0_0 z
  · exact e0_1 z
  · exact e0_2 z
  · exact e0_3 z
  · exact e0_4 z
  · exact e0_5 z
  · exact e0_6 z
  · exact e0_7 z
  · exact e0_8 z
  · exact e0_9 z
  · exact e0_10 z
  · exact e0_11 z
  · exact e0_12 z
  · exact e0_13 z
  · exact e0_14 z
  · exact e0_15 z
  · exact e0_16 z
  · exact e0_17 z
  · exact e0_18 z
  · exact e0_19 z
  · exact e0_20 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap gradient)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

theorem e1_0 (z : Root.Vector) : gradient (chartMap z) 1 0 = v770 z := by
  rw [Affines.Upper.StressChart.Circuit.a770]
  norm_num [gradient]

theorem e1_1 (z : Root.Vector) : gradient (chartMap z) 1 1 = v770 z := by
  rw [Affines.Upper.StressChart.Circuit.a770]
  norm_num [gradient]

theorem e1_2 (z : Root.Vector) : gradient (chartMap z) 1 2 = v770 z := by
  rw [Affines.Upper.StressChart.Circuit.a770]
  norm_num [gradient]

theorem e1_3 (z : Root.Vector) : gradient (chartMap z) 1 3 = v770 z := by
  rw [Affines.Upper.StressChart.Circuit.a770]
  norm_num [gradient]

theorem e1_4 (z : Root.Vector) : gradient (chartMap z) 1 4 = v770 z := by
  rw [Affines.Upper.StressChart.Circuit.a770]
  norm_num [gradient]

theorem e1_5 (z : Root.Vector) : gradient (chartMap z) 1 5 = v770 z := by
  rw [Affines.Upper.StressChart.Circuit.a770]
  norm_num [gradient]

theorem e1_6 (z : Root.Vector) : gradient (chartMap z) 1 6 = v773 z := by
  rw [Affines.Upper.StressChart.Circuit.a773]
  norm_num [gradient]
  ring

theorem e1_7 (z : Root.Vector) : gradient (chartMap z) 1 7 = v776 z := by
  rw [Affines.Upper.StressChart.Circuit.a776]
  norm_num [gradient]
  ring

theorem e1_8 (z : Root.Vector) : gradient (chartMap z) 1 8 = v770 z := by
  rw [Affines.Upper.StressChart.Circuit.a770]
  norm_num [gradient]

theorem e1_9 (z : Root.Vector) : gradient (chartMap z) 1 9 = v779 z := by
  rw [Affines.Upper.StressChart.Circuit.a779]
  norm_num [gradient]
  ring

theorem e1_10 (z : Root.Vector) : gradient (chartMap z) 1 10 = v782 z := by
  rw [Affines.Upper.StressChart.Circuit.a782]
  norm_num [gradient]
  ring

theorem e1_11 (z : Root.Vector) : gradient (chartMap z) 1 11 = v770 z := by
  rw [Affines.Upper.StressChart.Circuit.a770]
  norm_num [gradient]

theorem e1_12 (z : Root.Vector) : gradient (chartMap z) 1 12 = v770 z := by
  rw [Affines.Upper.StressChart.Circuit.a770]
  norm_num [gradient]

theorem e1_13 (z : Root.Vector) : gradient (chartMap z) 1 13 = v770 z := by
  rw [Affines.Upper.StressChart.Circuit.a770]
  norm_num [gradient]

theorem e1_14 (z : Root.Vector) : gradient (chartMap z) 1 14 = v770 z := by
  rw [Affines.Upper.StressChart.Circuit.a770]
  norm_num [gradient]

theorem e1_15 (z : Root.Vector) : gradient (chartMap z) 1 15 = v770 z := by
  rw [Affines.Upper.StressChart.Circuit.a770]
  norm_num [gradient]

theorem e1_16 (z : Root.Vector) : gradient (chartMap z) 1 16 = v770 z := by
  rw [Affines.Upper.StressChart.Circuit.a770]
  norm_num [gradient]

theorem e1_17 (z : Root.Vector) : gradient (chartMap z) 1 17 = v770 z := by
  rw [Affines.Upper.StressChart.Circuit.a770]
  norm_num [gradient]

theorem e1_18 (z : Root.Vector) : gradient (chartMap z) 1 18 = v770 z := by
  rw [Affines.Upper.StressChart.Circuit.a770]
  norm_num [gradient]

theorem e1_19 (z : Root.Vector) : gradient (chartMap z) 1 19 = v770 z := by
  rw [Affines.Upper.StressChart.Circuit.a770]
  norm_num [gradient]

theorem e1_20 (z : Root.Vector) : gradient (chartMap z) 1 20 = v783 z := by
  rw [Affines.Upper.StressChart.Circuit.a783]
  norm_num [gradient]

theorem row1 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 1 j = (((Matrix.vecCons (v770 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v773 z) (Matrix.vecCons (v776 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v779 z) (Matrix.vecCons (v782 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v770 z) (Matrix.vecCons (v783 z) Matrix.vecEmpty))))))))))))))))))))) : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e1_0 z
  · exact e1_1 z
  · exact e1_2 z
  · exact e1_3 z
  · exact e1_4 z
  · exact e1_5 z
  · exact e1_6 z
  · exact e1_7 z
  · exact e1_8 z
  · exact e1_9 z
  · exact e1_10 z
  · exact e1_11 z
  · exact e1_12 z
  · exact e1_13 z
  · exact e1_14 z
  · exact e1_15 z
  · exact e1_16 z
  · exact e1_17 z
  · exact e1_18 z
  · exact e1_19 z
  · exact e1_20 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap gradient)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

theorem e2_0 (z : Root.Vector) : gradient (chartMap z) 2 0 = v791 z := by
  rw [Affines.Upper.StressChart.Circuit.a791]
  norm_num [gradient]

theorem e2_1 (z : Root.Vector) : gradient (chartMap z) 2 1 = v791 z := by
  rw [Affines.Upper.StressChart.Circuit.a791]
  norm_num [gradient]

theorem e2_2 (z : Root.Vector) : gradient (chartMap z) 2 2 = v794 z := by
  rw [Affines.Upper.StressChart.Circuit.a794]
  norm_num [gradient]
  ring

theorem e2_3 (z : Root.Vector) : gradient (chartMap z) 2 3 = v797 z := by
  rw [Affines.Upper.StressChart.Circuit.a797]
  norm_num [gradient]
  ring

theorem e2_4 (z : Root.Vector) : gradient (chartMap z) 2 4 = v791 z := by
  rw [Affines.Upper.StressChart.Circuit.a791]
  norm_num [gradient]

theorem e2_5 (z : Root.Vector) : gradient (chartMap z) 2 5 = v791 z := by
  rw [Affines.Upper.StressChart.Circuit.a791]
  norm_num [gradient]

theorem e2_6 (z : Root.Vector) : gradient (chartMap z) 2 6 = v791 z := by
  rw [Affines.Upper.StressChart.Circuit.a791]
  norm_num [gradient]

theorem e2_7 (z : Root.Vector) : gradient (chartMap z) 2 7 = v791 z := by
  rw [Affines.Upper.StressChart.Circuit.a791]
  norm_num [gradient]

theorem e2_8 (z : Root.Vector) : gradient (chartMap z) 2 8 = v791 z := by
  rw [Affines.Upper.StressChart.Circuit.a791]
  norm_num [gradient]

theorem e2_9 (z : Root.Vector) : gradient (chartMap z) 2 9 = v800 z := by
  rw [Affines.Upper.StressChart.Circuit.a800]
  norm_num [gradient]
  ring

theorem e2_10 (z : Root.Vector) : gradient (chartMap z) 2 10 = v797 z := by
  rw [Affines.Upper.StressChart.Circuit.a797]
  norm_num [gradient]
  ring

theorem e2_11 (z : Root.Vector) : gradient (chartMap z) 2 11 = v791 z := by
  rw [Affines.Upper.StressChart.Circuit.a791]
  norm_num [gradient]

theorem e2_12 (z : Root.Vector) : gradient (chartMap z) 2 12 = v791 z := by
  rw [Affines.Upper.StressChart.Circuit.a791]
  norm_num [gradient]

theorem e2_13 (z : Root.Vector) : gradient (chartMap z) 2 13 = v791 z := by
  rw [Affines.Upper.StressChart.Circuit.a791]
  norm_num [gradient]

theorem e2_14 (z : Root.Vector) : gradient (chartMap z) 2 14 = v791 z := by
  rw [Affines.Upper.StressChart.Circuit.a791]
  norm_num [gradient]

theorem e2_15 (z : Root.Vector) : gradient (chartMap z) 2 15 = v791 z := by
  rw [Affines.Upper.StressChart.Circuit.a791]
  norm_num [gradient]

theorem e2_16 (z : Root.Vector) : gradient (chartMap z) 2 16 = v791 z := by
  rw [Affines.Upper.StressChart.Circuit.a791]
  norm_num [gradient]

theorem e2_17 (z : Root.Vector) : gradient (chartMap z) 2 17 = v791 z := by
  rw [Affines.Upper.StressChart.Circuit.a791]
  norm_num [gradient]

theorem e2_18 (z : Root.Vector) : gradient (chartMap z) 2 18 = v791 z := by
  rw [Affines.Upper.StressChart.Circuit.a791]
  norm_num [gradient]

theorem e2_19 (z : Root.Vector) : gradient (chartMap z) 2 19 = v791 z := by
  rw [Affines.Upper.StressChart.Circuit.a791]
  norm_num [gradient]

theorem e2_20 (z : Root.Vector) : gradient (chartMap z) 2 20 = v801 z := by
  rw [Affines.Upper.StressChart.Circuit.a801]
  norm_num [gradient]

theorem row2 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 2 j = (((Matrix.vecCons (v791 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v794 z) (Matrix.vecCons (v797 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v800 z) (Matrix.vecCons (v797 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v791 z) (Matrix.vecCons (v801 z) Matrix.vecEmpty))))))))))))))))))))) : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e2_0 z
  · exact e2_1 z
  · exact e2_2 z
  · exact e2_3 z
  · exact e2_4 z
  · exact e2_5 z
  · exact e2_6 z
  · exact e2_7 z
  · exact e2_8 z
  · exact e2_9 z
  · exact e2_10 z
  · exact e2_11 z
  · exact e2_12 z
  · exact e2_13 z
  · exact e2_14 z
  · exact e2_15 z
  · exact e2_16 z
  · exact e2_17 z
  · exact e2_18 z
  · exact e2_19 z
  · exact e2_20 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap gradient)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

theorem e3_0 (z : Root.Vector) : gradient (chartMap z) 3 0 = v811 z := by
  rw [Affines.Upper.StressChart.Circuit.a811]
  norm_num [gradient]
  ring

theorem e3_1 (z : Root.Vector) : gradient (chartMap z) 3 1 = v815 z := by
  rw [Affines.Upper.StressChart.Circuit.a815]
  norm_num [gradient]
  ring

theorem e3_2 (z : Root.Vector) : gradient (chartMap z) 3 2 = v817 z := by
  rw [Affines.Upper.StressChart.Circuit.a817]
  norm_num [gradient]

theorem e3_3 (z : Root.Vector) : gradient (chartMap z) 3 3 = v817 z := by
  rw [Affines.Upper.StressChart.Circuit.a817]
  norm_num [gradient]

theorem e3_4 (z : Root.Vector) : gradient (chartMap z) 3 4 = v817 z := by
  rw [Affines.Upper.StressChart.Circuit.a817]
  norm_num [gradient]

theorem e3_5 (z : Root.Vector) : gradient (chartMap z) 3 5 = v817 z := by
  rw [Affines.Upper.StressChart.Circuit.a817]
  norm_num [gradient]

theorem e3_6 (z : Root.Vector) : gradient (chartMap z) 3 6 = v817 z := by
  rw [Affines.Upper.StressChart.Circuit.a817]
  norm_num [gradient]

theorem e3_7 (z : Root.Vector) : gradient (chartMap z) 3 7 = v817 z := by
  rw [Affines.Upper.StressChart.Circuit.a817]
  norm_num [gradient]

theorem e3_8 (z : Root.Vector) : gradient (chartMap z) 3 8 = v817 z := by
  rw [Affines.Upper.StressChart.Circuit.a817]
  norm_num [gradient]

theorem e3_9 (z : Root.Vector) : gradient (chartMap z) 3 9 = v817 z := by
  rw [Affines.Upper.StressChart.Circuit.a817]
  norm_num [gradient]

theorem e3_10 (z : Root.Vector) : gradient (chartMap z) 3 10 = v817 z := by
  rw [Affines.Upper.StressChart.Circuit.a817]
  norm_num [gradient]

theorem e3_11 (z : Root.Vector) : gradient (chartMap z) 3 11 = v820 z := by
  rw [Affines.Upper.StressChart.Circuit.a820]
  norm_num [gradient]
  ring

theorem e3_12 (z : Root.Vector) : gradient (chartMap z) 3 12 = v823 z := by
  rw [Affines.Upper.StressChart.Circuit.a823]
  norm_num [gradient]
  ring

theorem e3_13 (z : Root.Vector) : gradient (chartMap z) 3 13 = v817 z := by
  rw [Affines.Upper.StressChart.Circuit.a817]
  norm_num [gradient]

theorem e3_14 (z : Root.Vector) : gradient (chartMap z) 3 14 = v817 z := by
  rw [Affines.Upper.StressChart.Circuit.a817]
  norm_num [gradient]

theorem e3_15 (z : Root.Vector) : gradient (chartMap z) 3 15 = v817 z := by
  rw [Affines.Upper.StressChart.Circuit.a817]
  norm_num [gradient]

theorem e3_16 (z : Root.Vector) : gradient (chartMap z) 3 16 = v817 z := by
  rw [Affines.Upper.StressChart.Circuit.a817]
  norm_num [gradient]

theorem e3_17 (z : Root.Vector) : gradient (chartMap z) 3 17 = v817 z := by
  rw [Affines.Upper.StressChart.Circuit.a817]
  norm_num [gradient]

theorem e3_18 (z : Root.Vector) : gradient (chartMap z) 3 18 = v817 z := by
  rw [Affines.Upper.StressChart.Circuit.a817]
  norm_num [gradient]

theorem e3_19 (z : Root.Vector) : gradient (chartMap z) 3 19 = v817 z := by
  rw [Affines.Upper.StressChart.Circuit.a817]
  norm_num [gradient]

theorem e3_20 (z : Root.Vector) : gradient (chartMap z) 3 20 = v824 z := by
  rw [Affines.Upper.StressChart.Circuit.a824]
  norm_num [gradient]

theorem row3 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 3 j = (((Matrix.vecCons (v811 z) (Matrix.vecCons (v815 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v820 z) (Matrix.vecCons (v823 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v817 z) (Matrix.vecCons (v824 z) Matrix.vecEmpty))))))))))))))))))))) : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e3_0 z
  · exact e3_1 z
  · exact e3_2 z
  · exact e3_3 z
  · exact e3_4 z
  · exact e3_5 z
  · exact e3_6 z
  · exact e3_7 z
  · exact e3_8 z
  · exact e3_9 z
  · exact e3_10 z
  · exact e3_11 z
  · exact e3_12 z
  · exact e3_13 z
  · exact e3_14 z
  · exact e3_15 z
  · exact e3_16 z
  · exact e3_17 z
  · exact e3_18 z
  · exact e3_19 z
  · exact e3_20 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap gradient)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

theorem e4_0 (z : Root.Vector) : gradient (chartMap z) 4 0 = v830 z := by
  rw [Affines.Upper.StressChart.Circuit.a830]
  norm_num [gradient]

theorem e4_1 (z : Root.Vector) : gradient (chartMap z) 4 1 = v830 z := by
  rw [Affines.Upper.StressChart.Circuit.a830]
  norm_num [gradient]

theorem e4_2 (z : Root.Vector) : gradient (chartMap z) 4 2 = v830 z := by
  rw [Affines.Upper.StressChart.Circuit.a830]
  norm_num [gradient]

theorem e4_3 (z : Root.Vector) : gradient (chartMap z) 4 3 = v830 z := by
  rw [Affines.Upper.StressChart.Circuit.a830]
  norm_num [gradient]

theorem e4_4 (z : Root.Vector) : gradient (chartMap z) 4 4 = v830 z := by
  rw [Affines.Upper.StressChart.Circuit.a830]
  norm_num [gradient]

theorem e4_5 (z : Root.Vector) : gradient (chartMap z) 4 5 = v830 z := by
  rw [Affines.Upper.StressChart.Circuit.a830]
  norm_num [gradient]

theorem e4_6 (z : Root.Vector) : gradient (chartMap z) 4 6 = v833 z := by
  rw [Affines.Upper.StressChart.Circuit.a833]
  norm_num [gradient]
  ring

theorem e4_7 (z : Root.Vector) : gradient (chartMap z) 4 7 = v836 z := by
  rw [Affines.Upper.StressChart.Circuit.a836]
  norm_num [gradient]
  ring

theorem e4_8 (z : Root.Vector) : gradient (chartMap z) 4 8 = v830 z := by
  rw [Affines.Upper.StressChart.Circuit.a830]
  norm_num [gradient]

theorem e4_9 (z : Root.Vector) : gradient (chartMap z) 4 9 = v830 z := by
  rw [Affines.Upper.StressChart.Circuit.a830]
  norm_num [gradient]

theorem e4_10 (z : Root.Vector) : gradient (chartMap z) 4 10 = v830 z := by
  rw [Affines.Upper.StressChart.Circuit.a830]
  norm_num [gradient]

theorem e4_11 (z : Root.Vector) : gradient (chartMap z) 4 11 = v839 z := by
  rw [Affines.Upper.StressChart.Circuit.a839]
  norm_num [gradient]
  ring

theorem e4_12 (z : Root.Vector) : gradient (chartMap z) 4 12 = v842 z := by
  rw [Affines.Upper.StressChart.Circuit.a842]
  norm_num [gradient]
  ring

theorem e4_13 (z : Root.Vector) : gradient (chartMap z) 4 13 = v830 z := by
  rw [Affines.Upper.StressChart.Circuit.a830]
  norm_num [gradient]

theorem e4_14 (z : Root.Vector) : gradient (chartMap z) 4 14 = v830 z := by
  rw [Affines.Upper.StressChart.Circuit.a830]
  norm_num [gradient]

theorem e4_15 (z : Root.Vector) : gradient (chartMap z) 4 15 = v830 z := by
  rw [Affines.Upper.StressChart.Circuit.a830]
  norm_num [gradient]

theorem e4_16 (z : Root.Vector) : gradient (chartMap z) 4 16 = v830 z := by
  rw [Affines.Upper.StressChart.Circuit.a830]
  norm_num [gradient]

theorem e4_17 (z : Root.Vector) : gradient (chartMap z) 4 17 = v830 z := by
  rw [Affines.Upper.StressChart.Circuit.a830]
  norm_num [gradient]

theorem e4_18 (z : Root.Vector) : gradient (chartMap z) 4 18 = v830 z := by
  rw [Affines.Upper.StressChart.Circuit.a830]
  norm_num [gradient]

theorem e4_19 (z : Root.Vector) : gradient (chartMap z) 4 19 = v830 z := by
  rw [Affines.Upper.StressChart.Circuit.a830]
  norm_num [gradient]

theorem e4_20 (z : Root.Vector) : gradient (chartMap z) 4 20 = v843 z := by
  rw [Affines.Upper.StressChart.Circuit.a843]
  norm_num [gradient]

theorem row4 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 4 j = (((Matrix.vecCons (v830 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v833 z) (Matrix.vecCons (v836 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v839 z) (Matrix.vecCons (v842 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v830 z) (Matrix.vecCons (v843 z) Matrix.vecEmpty))))))))))))))))))))) : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e4_0 z
  · exact e4_1 z
  · exact e4_2 z
  · exact e4_3 z
  · exact e4_4 z
  · exact e4_5 z
  · exact e4_6 z
  · exact e4_7 z
  · exact e4_8 z
  · exact e4_9 z
  · exact e4_10 z
  · exact e4_11 z
  · exact e4_12 z
  · exact e4_13 z
  · exact e4_14 z
  · exact e4_15 z
  · exact e4_16 z
  · exact e4_17 z
  · exact e4_18 z
  · exact e4_19 z
  · exact e4_20 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap gradient)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

theorem e5_0 (z : Root.Vector) : gradient (chartMap z) 5 0 = v849 z := by
  rw [Affines.Upper.StressChart.Circuit.a849]
  norm_num [gradient]

theorem e5_1 (z : Root.Vector) : gradient (chartMap z) 5 1 = v849 z := by
  rw [Affines.Upper.StressChart.Circuit.a849]
  norm_num [gradient]

theorem e5_2 (z : Root.Vector) : gradient (chartMap z) 5 2 = v849 z := by
  rw [Affines.Upper.StressChart.Circuit.a849]
  norm_num [gradient]

theorem e5_3 (z : Root.Vector) : gradient (chartMap z) 5 3 = v849 z := by
  rw [Affines.Upper.StressChart.Circuit.a849]
  norm_num [gradient]

theorem e5_4 (z : Root.Vector) : gradient (chartMap z) 5 4 = v849 z := by
  rw [Affines.Upper.StressChart.Circuit.a849]
  norm_num [gradient]

theorem e5_5 (z : Root.Vector) : gradient (chartMap z) 5 5 = v849 z := by
  rw [Affines.Upper.StressChart.Circuit.a849]
  norm_num [gradient]

theorem e5_6 (z : Root.Vector) : gradient (chartMap z) 5 6 = v849 z := by
  rw [Affines.Upper.StressChart.Circuit.a849]
  norm_num [gradient]

theorem e5_7 (z : Root.Vector) : gradient (chartMap z) 5 7 = v849 z := by
  rw [Affines.Upper.StressChart.Circuit.a849]
  norm_num [gradient]

theorem e5_8 (z : Root.Vector) : gradient (chartMap z) 5 8 = v852 z := by
  rw [Affines.Upper.StressChart.Circuit.a852]
  norm_num [gradient]
  ring

theorem e5_9 (z : Root.Vector) : gradient (chartMap z) 5 9 = v849 z := by
  rw [Affines.Upper.StressChart.Circuit.a849]
  norm_num [gradient]

theorem e5_10 (z : Root.Vector) : gradient (chartMap z) 5 10 = v849 z := by
  rw [Affines.Upper.StressChart.Circuit.a849]
  norm_num [gradient]

theorem e5_11 (z : Root.Vector) : gradient (chartMap z) 5 11 = v855 z := by
  rw [Affines.Upper.StressChart.Circuit.a855]
  norm_num [gradient]
  ring

theorem e5_12 (z : Root.Vector) : gradient (chartMap z) 5 12 = v858 z := by
  rw [Affines.Upper.StressChart.Circuit.a858]
  norm_num [gradient]

theorem e5_13 (z : Root.Vector) : gradient (chartMap z) 5 13 = v849 z := by
  rw [Affines.Upper.StressChart.Circuit.a849]
  norm_num [gradient]

theorem e5_14 (z : Root.Vector) : gradient (chartMap z) 5 14 = v849 z := by
  rw [Affines.Upper.StressChart.Circuit.a849]
  norm_num [gradient]

theorem e5_15 (z : Root.Vector) : gradient (chartMap z) 5 15 = v849 z := by
  rw [Affines.Upper.StressChart.Circuit.a849]
  norm_num [gradient]

theorem e5_16 (z : Root.Vector) : gradient (chartMap z) 5 16 = v849 z := by
  rw [Affines.Upper.StressChart.Circuit.a849]
  norm_num [gradient]

theorem e5_17 (z : Root.Vector) : gradient (chartMap z) 5 17 = v849 z := by
  rw [Affines.Upper.StressChart.Circuit.a849]
  norm_num [gradient]

theorem e5_18 (z : Root.Vector) : gradient (chartMap z) 5 18 = v849 z := by
  rw [Affines.Upper.StressChart.Circuit.a849]
  norm_num [gradient]

theorem e5_19 (z : Root.Vector) : gradient (chartMap z) 5 19 = v849 z := by
  rw [Affines.Upper.StressChart.Circuit.a849]
  norm_num [gradient]

theorem e5_20 (z : Root.Vector) : gradient (chartMap z) 5 20 = v859 z := by
  rw [Affines.Upper.StressChart.Circuit.a859]
  norm_num [gradient]

theorem row5 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 5 j = (((Matrix.vecCons (v849 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v852 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v855 z) (Matrix.vecCons (v858 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v849 z) (Matrix.vecCons (v859 z) Matrix.vecEmpty))))))))))))))))))))) : Fin 21 → ℝ) j) := by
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

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap gradient)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

theorem e6_0 (z : Root.Vector) : gradient (chartMap z) 6 0 = v868 z := by
  rw [Affines.Upper.StressChart.Circuit.a868]
  norm_num [gradient]

theorem e6_1 (z : Root.Vector) : gradient (chartMap z) 6 1 = v868 z := by
  rw [Affines.Upper.StressChart.Circuit.a868]
  norm_num [gradient]

theorem e6_2 (z : Root.Vector) : gradient (chartMap z) 6 2 = v868 z := by
  rw [Affines.Upper.StressChart.Circuit.a868]
  norm_num [gradient]

theorem e6_3 (z : Root.Vector) : gradient (chartMap z) 6 3 = v868 z := by
  rw [Affines.Upper.StressChart.Circuit.a868]
  norm_num [gradient]

theorem e6_4 (z : Root.Vector) : gradient (chartMap z) 6 4 = v872 z := by
  rw [Affines.Upper.StressChart.Circuit.a872]
  norm_num [gradient]
  ring

theorem e6_5 (z : Root.Vector) : gradient (chartMap z) 6 5 = v868 z := by
  rw [Affines.Upper.StressChart.Circuit.a868]
  norm_num [gradient]

theorem e6_6 (z : Root.Vector) : gradient (chartMap z) 6 6 = v868 z := by
  rw [Affines.Upper.StressChart.Circuit.a868]
  norm_num [gradient]

theorem e6_7 (z : Root.Vector) : gradient (chartMap z) 6 7 = v868 z := by
  rw [Affines.Upper.StressChart.Circuit.a868]
  norm_num [gradient]

theorem e6_8 (z : Root.Vector) : gradient (chartMap z) 6 8 = v868 z := by
  rw [Affines.Upper.StressChart.Circuit.a868]
  norm_num [gradient]

theorem e6_9 (z : Root.Vector) : gradient (chartMap z) 6 9 = v868 z := by
  rw [Affines.Upper.StressChart.Circuit.a868]
  norm_num [gradient]

theorem e6_10 (z : Root.Vector) : gradient (chartMap z) 6 10 = v868 z := by
  rw [Affines.Upper.StressChart.Circuit.a868]
  norm_num [gradient]

theorem e6_11 (z : Root.Vector) : gradient (chartMap z) 6 11 = v868 z := by
  rw [Affines.Upper.StressChart.Circuit.a868]
  norm_num [gradient]

theorem e6_12 (z : Root.Vector) : gradient (chartMap z) 6 12 = v868 z := by
  rw [Affines.Upper.StressChart.Circuit.a868]
  norm_num [gradient]

theorem e6_13 (z : Root.Vector) : gradient (chartMap z) 6 13 = v877 z := by
  rw [Affines.Upper.StressChart.Circuit.a877]
  norm_num [gradient]
  ring

theorem e6_14 (z : Root.Vector) : gradient (chartMap z) 6 14 = v868 z := by
  rw [Affines.Upper.StressChart.Circuit.a868]
  norm_num [gradient]

theorem e6_15 (z : Root.Vector) : gradient (chartMap z) 6 15 = v868 z := by
  rw [Affines.Upper.StressChart.Circuit.a868]
  norm_num [gradient]

theorem e6_16 (z : Root.Vector) : gradient (chartMap z) 6 16 = v868 z := by
  rw [Affines.Upper.StressChart.Circuit.a868]
  norm_num [gradient]

theorem e6_17 (z : Root.Vector) : gradient (chartMap z) 6 17 = v868 z := by
  rw [Affines.Upper.StressChart.Circuit.a868]
  norm_num [gradient]

theorem e6_18 (z : Root.Vector) : gradient (chartMap z) 6 18 = v868 z := by
  rw [Affines.Upper.StressChart.Circuit.a868]
  norm_num [gradient]

theorem e6_19 (z : Root.Vector) : gradient (chartMap z) 6 19 = v868 z := by
  rw [Affines.Upper.StressChart.Circuit.a868]
  norm_num [gradient]

theorem e6_20 (z : Root.Vector) : gradient (chartMap z) 6 20 = v878 z := by
  rw [Affines.Upper.StressChart.Circuit.a878]
  norm_num [gradient]

theorem row6 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 6 j = (((Matrix.vecCons (v868 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v872 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v877 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v868 z) (Matrix.vecCons (v878 z) Matrix.vecEmpty))))))))))))))))))))) : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e6_0 z
  · exact e6_1 z
  · exact e6_2 z
  · exact e6_3 z
  · exact e6_4 z
  · exact e6_5 z
  · exact e6_6 z
  · exact e6_7 z
  · exact e6_8 z
  · exact e6_9 z
  · exact e6_10 z
  · exact e6_11 z
  · exact e6_12 z
  · exact e6_13 z
  · exact e6_14 z
  · exact e6_15 z
  · exact e6_16 z
  · exact e6_17 z
  · exact e6_18 z
  · exact e6_19 z
  · exact e6_20 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap gradient)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

theorem e7_0 (z : Root.Vector) : gradient (chartMap z) 7 0 = v885 z := by
  rw [Affines.Upper.StressChart.Circuit.a885]
  norm_num [gradient]

theorem e7_1 (z : Root.Vector) : gradient (chartMap z) 7 1 = v885 z := by
  rw [Affines.Upper.StressChart.Circuit.a885]
  norm_num [gradient]

theorem e7_2 (z : Root.Vector) : gradient (chartMap z) 7 2 = v885 z := by
  rw [Affines.Upper.StressChart.Circuit.a885]
  norm_num [gradient]

theorem e7_3 (z : Root.Vector) : gradient (chartMap z) 7 3 = v885 z := by
  rw [Affines.Upper.StressChart.Circuit.a885]
  norm_num [gradient]

theorem e7_4 (z : Root.Vector) : gradient (chartMap z) 7 4 = v885 z := by
  rw [Affines.Upper.StressChart.Circuit.a885]
  norm_num [gradient]

theorem e7_5 (z : Root.Vector) : gradient (chartMap z) 7 5 = v885 z := by
  rw [Affines.Upper.StressChart.Circuit.a885]
  norm_num [gradient]

theorem e7_6 (z : Root.Vector) : gradient (chartMap z) 7 6 = v888 z := by
  rw [Affines.Upper.StressChart.Circuit.a888]
  norm_num [gradient]
  ring

theorem e7_7 (z : Root.Vector) : gradient (chartMap z) 7 7 = v891 z := by
  rw [Affines.Upper.StressChart.Circuit.a891]
  norm_num [gradient]
  ring

theorem e7_8 (z : Root.Vector) : gradient (chartMap z) 7 8 = v885 z := by
  rw [Affines.Upper.StressChart.Circuit.a885]
  norm_num [gradient]

theorem e7_9 (z : Root.Vector) : gradient (chartMap z) 7 9 = v885 z := by
  rw [Affines.Upper.StressChart.Circuit.a885]
  norm_num [gradient]

theorem e7_10 (z : Root.Vector) : gradient (chartMap z) 7 10 = v885 z := by
  rw [Affines.Upper.StressChart.Circuit.a885]
  norm_num [gradient]

theorem e7_11 (z : Root.Vector) : gradient (chartMap z) 7 11 = v885 z := by
  rw [Affines.Upper.StressChart.Circuit.a885]
  norm_num [gradient]

theorem e7_12 (z : Root.Vector) : gradient (chartMap z) 7 12 = v885 z := by
  rw [Affines.Upper.StressChart.Circuit.a885]
  norm_num [gradient]

theorem e7_13 (z : Root.Vector) : gradient (chartMap z) 7 13 = v895 z := by
  rw [Affines.Upper.StressChart.Circuit.a895]
  norm_num [gradient]
  ring

theorem e7_14 (z : Root.Vector) : gradient (chartMap z) 7 14 = v885 z := by
  rw [Affines.Upper.StressChart.Circuit.a885]
  norm_num [gradient]

theorem e7_15 (z : Root.Vector) : gradient (chartMap z) 7 15 = v885 z := by
  rw [Affines.Upper.StressChart.Circuit.a885]
  norm_num [gradient]

theorem e7_16 (z : Root.Vector) : gradient (chartMap z) 7 16 = v885 z := by
  rw [Affines.Upper.StressChart.Circuit.a885]
  norm_num [gradient]

theorem e7_17 (z : Root.Vector) : gradient (chartMap z) 7 17 = v885 z := by
  rw [Affines.Upper.StressChart.Circuit.a885]
  norm_num [gradient]

theorem e7_18 (z : Root.Vector) : gradient (chartMap z) 7 18 = v885 z := by
  rw [Affines.Upper.StressChart.Circuit.a885]
  norm_num [gradient]

theorem e7_19 (z : Root.Vector) : gradient (chartMap z) 7 19 = v885 z := by
  rw [Affines.Upper.StressChart.Circuit.a885]
  norm_num [gradient]

theorem e7_20 (z : Root.Vector) : gradient (chartMap z) 7 20 = v896 z := by
  rw [Affines.Upper.StressChart.Circuit.a896]
  norm_num [gradient]

theorem row7 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 7 j = (((Matrix.vecCons (v885 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v888 z) (Matrix.vecCons (v891 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v895 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v885 z) (Matrix.vecCons (v896 z) Matrix.vecEmpty))))))))))))))))))))) : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e7_0 z
  · exact e7_1 z
  · exact e7_2 z
  · exact e7_3 z
  · exact e7_4 z
  · exact e7_5 z
  · exact e7_6 z
  · exact e7_7 z
  · exact e7_8 z
  · exact e7_9 z
  · exact e7_10 z
  · exact e7_11 z
  · exact e7_12 z
  · exact e7_13 z
  · exact e7_14 z
  · exact e7_15 z
  · exact e7_16 z
  · exact e7_17 z
  · exact e7_18 z
  · exact e7_19 z
  · exact e7_20 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap gradient)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

theorem e8_0 (z : Root.Vector) : gradient (chartMap z) 8 0 = v906 z := by
  rw [Affines.Upper.StressChart.Circuit.a906]
  norm_num [gradient]

theorem e8_1 (z : Root.Vector) : gradient (chartMap z) 8 1 = v906 z := by
  rw [Affines.Upper.StressChart.Circuit.a906]
  norm_num [gradient]

theorem e8_2 (z : Root.Vector) : gradient (chartMap z) 8 2 = v906 z := by
  rw [Affines.Upper.StressChart.Circuit.a906]
  norm_num [gradient]

theorem e8_3 (z : Root.Vector) : gradient (chartMap z) 8 3 = v906 z := by
  rw [Affines.Upper.StressChart.Circuit.a906]
  norm_num [gradient]

theorem e8_4 (z : Root.Vector) : gradient (chartMap z) 8 4 = v906 z := by
  rw [Affines.Upper.StressChart.Circuit.a906]
  norm_num [gradient]

theorem e8_5 (z : Root.Vector) : gradient (chartMap z) 8 5 = v910 z := by
  rw [Affines.Upper.StressChart.Circuit.a910]
  norm_num [gradient]
  ring

theorem e8_6 (z : Root.Vector) : gradient (chartMap z) 8 6 = v906 z := by
  rw [Affines.Upper.StressChart.Circuit.a906]
  norm_num [gradient]

theorem e8_7 (z : Root.Vector) : gradient (chartMap z) 8 7 = v906 z := by
  rw [Affines.Upper.StressChart.Circuit.a906]
  norm_num [gradient]

theorem e8_8 (z : Root.Vector) : gradient (chartMap z) 8 8 = v906 z := by
  rw [Affines.Upper.StressChart.Circuit.a906]
  norm_num [gradient]

theorem e8_9 (z : Root.Vector) : gradient (chartMap z) 8 9 = v906 z := by
  rw [Affines.Upper.StressChart.Circuit.a906]
  norm_num [gradient]

theorem e8_10 (z : Root.Vector) : gradient (chartMap z) 8 10 = v906 z := by
  rw [Affines.Upper.StressChart.Circuit.a906]
  norm_num [gradient]

theorem e8_11 (z : Root.Vector) : gradient (chartMap z) 8 11 = v906 z := by
  rw [Affines.Upper.StressChart.Circuit.a906]
  norm_num [gradient]

theorem e8_12 (z : Root.Vector) : gradient (chartMap z) 8 12 = v906 z := by
  rw [Affines.Upper.StressChart.Circuit.a906]
  norm_num [gradient]

theorem e8_13 (z : Root.Vector) : gradient (chartMap z) 8 13 = v906 z := by
  rw [Affines.Upper.StressChart.Circuit.a906]
  norm_num [gradient]

theorem e8_14 (z : Root.Vector) : gradient (chartMap z) 8 14 = v913 z := by
  rw [Affines.Upper.StressChart.Circuit.a913]
  norm_num [gradient]
  ring

theorem e8_15 (z : Root.Vector) : gradient (chartMap z) 8 15 = v906 z := by
  rw [Affines.Upper.StressChart.Circuit.a906]
  norm_num [gradient]

theorem e8_16 (z : Root.Vector) : gradient (chartMap z) 8 16 = v906 z := by
  rw [Affines.Upper.StressChart.Circuit.a906]
  norm_num [gradient]

theorem e8_17 (z : Root.Vector) : gradient (chartMap z) 8 17 = v906 z := by
  rw [Affines.Upper.StressChart.Circuit.a906]
  norm_num [gradient]

theorem e8_18 (z : Root.Vector) : gradient (chartMap z) 8 18 = v906 z := by
  rw [Affines.Upper.StressChart.Circuit.a906]
  norm_num [gradient]

theorem e8_19 (z : Root.Vector) : gradient (chartMap z) 8 19 = v906 z := by
  rw [Affines.Upper.StressChart.Circuit.a906]
  norm_num [gradient]

theorem e8_20 (z : Root.Vector) : gradient (chartMap z) 8 20 = v914 z := by
  rw [Affines.Upper.StressChart.Circuit.a914]
  norm_num [gradient]

theorem row8 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 8 j = (((Matrix.vecCons (v906 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v910 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v913 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v906 z) (Matrix.vecCons (v914 z) Matrix.vecEmpty))))))))))))))))))))) : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e8_0 z
  · exact e8_1 z
  · exact e8_2 z
  · exact e8_3 z
  · exact e8_4 z
  · exact e8_5 z
  · exact e8_6 z
  · exact e8_7 z
  · exact e8_8 z
  · exact e8_9 z
  · exact e8_10 z
  · exact e8_11 z
  · exact e8_12 z
  · exact e8_13 z
  · exact e8_14 z
  · exact e8_15 z
  · exact e8_16 z
  · exact e8_17 z
  · exact e8_18 z
  · exact e8_19 z
  · exact e8_20 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap gradient)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

theorem e9_0 (z : Root.Vector) : gradient (chartMap z) 9 0 = v919 z := by
  rw [Affines.Upper.StressChart.Circuit.a919]
  norm_num [gradient]

theorem e9_1 (z : Root.Vector) : gradient (chartMap z) 9 1 = v919 z := by
  rw [Affines.Upper.StressChart.Circuit.a919]
  norm_num [gradient]

theorem e9_2 (z : Root.Vector) : gradient (chartMap z) 9 2 = v919 z := by
  rw [Affines.Upper.StressChart.Circuit.a919]
  norm_num [gradient]

theorem e9_3 (z : Root.Vector) : gradient (chartMap z) 9 3 = v919 z := by
  rw [Affines.Upper.StressChart.Circuit.a919]
  norm_num [gradient]

theorem e9_4 (z : Root.Vector) : gradient (chartMap z) 9 4 = v919 z := by
  rw [Affines.Upper.StressChart.Circuit.a919]
  norm_num [gradient]

theorem e9_5 (z : Root.Vector) : gradient (chartMap z) 9 5 = v919 z := by
  rw [Affines.Upper.StressChart.Circuit.a919]
  norm_num [gradient]

theorem e9_6 (z : Root.Vector) : gradient (chartMap z) 9 6 = v919 z := by
  rw [Affines.Upper.StressChart.Circuit.a919]
  norm_num [gradient]

theorem e9_7 (z : Root.Vector) : gradient (chartMap z) 9 7 = v919 z := by
  rw [Affines.Upper.StressChart.Circuit.a919]
  norm_num [gradient]

theorem e9_8 (z : Root.Vector) : gradient (chartMap z) 9 8 = v922 z := by
  rw [Affines.Upper.StressChart.Circuit.a922]
  norm_num [gradient]
  ring

theorem e9_9 (z : Root.Vector) : gradient (chartMap z) 9 9 = v919 z := by
  rw [Affines.Upper.StressChart.Circuit.a919]
  norm_num [gradient]

theorem e9_10 (z : Root.Vector) : gradient (chartMap z) 9 10 = v919 z := by
  rw [Affines.Upper.StressChart.Circuit.a919]
  norm_num [gradient]

theorem e9_11 (z : Root.Vector) : gradient (chartMap z) 9 11 = v919 z := by
  rw [Affines.Upper.StressChart.Circuit.a919]
  norm_num [gradient]

theorem e9_12 (z : Root.Vector) : gradient (chartMap z) 9 12 = v919 z := by
  rw [Affines.Upper.StressChart.Circuit.a919]
  norm_num [gradient]

theorem e9_13 (z : Root.Vector) : gradient (chartMap z) 9 13 = v919 z := by
  rw [Affines.Upper.StressChart.Circuit.a919]
  norm_num [gradient]

theorem e9_14 (z : Root.Vector) : gradient (chartMap z) 9 14 = v925 z := by
  rw [Affines.Upper.StressChart.Circuit.a925]
  norm_num [gradient]
  ring

theorem e9_15 (z : Root.Vector) : gradient (chartMap z) 9 15 = v919 z := by
  rw [Affines.Upper.StressChart.Circuit.a919]
  norm_num [gradient]

theorem e9_16 (z : Root.Vector) : gradient (chartMap z) 9 16 = v919 z := by
  rw [Affines.Upper.StressChart.Circuit.a919]
  norm_num [gradient]

theorem e9_17 (z : Root.Vector) : gradient (chartMap z) 9 17 = v919 z := by
  rw [Affines.Upper.StressChart.Circuit.a919]
  norm_num [gradient]

theorem e9_18 (z : Root.Vector) : gradient (chartMap z) 9 18 = v919 z := by
  rw [Affines.Upper.StressChart.Circuit.a919]
  norm_num [gradient]

theorem e9_19 (z : Root.Vector) : gradient (chartMap z) 9 19 = v919 z := by
  rw [Affines.Upper.StressChart.Circuit.a919]
  norm_num [gradient]

theorem e9_20 (z : Root.Vector) : gradient (chartMap z) 9 20 = v926 z := by
  rw [Affines.Upper.StressChart.Circuit.a926]
  norm_num [gradient]

theorem row9 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 9 j = (((Matrix.vecCons (v919 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v922 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v925 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v919 z) (Matrix.vecCons (v926 z) Matrix.vecEmpty))))))))))))))))))))) : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e9_0 z
  · exact e9_1 z
  · exact e9_2 z
  · exact e9_3 z
  · exact e9_4 z
  · exact e9_5 z
  · exact e9_6 z
  · exact e9_7 z
  · exact e9_8 z
  · exact e9_9 z
  · exact e9_10 z
  · exact e9_11 z
  · exact e9_12 z
  · exact e9_13 z
  · exact e9_14 z
  · exact e9_15 z
  · exact e9_16 z
  · exact e9_17 z
  · exact e9_18 z
  · exact e9_19 z
  · exact e9_20 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
end
