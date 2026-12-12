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

theorem e10_0 (z : Root.Vector) : gradient (chartMap z) 10 0 = v936 z := by
  rw [Affines.Upper.StressChart.Circuit.a936]
  norm_num [gradient]

theorem e10_1 (z : Root.Vector) : gradient (chartMap z) 10 1 = v936 z := by
  rw [Affines.Upper.StressChart.Circuit.a936]
  norm_num [gradient]

theorem e10_2 (z : Root.Vector) : gradient (chartMap z) 10 2 = v936 z := by
  rw [Affines.Upper.StressChart.Circuit.a936]
  norm_num [gradient]

theorem e10_3 (z : Root.Vector) : gradient (chartMap z) 10 3 = v936 z := by
  rw [Affines.Upper.StressChart.Circuit.a936]
  norm_num [gradient]

theorem e10_4 (z : Root.Vector) : gradient (chartMap z) 10 4 = v936 z := by
  rw [Affines.Upper.StressChart.Circuit.a936]
  norm_num [gradient]

theorem e10_5 (z : Root.Vector) : gradient (chartMap z) 10 5 = v940 z := by
  rw [Affines.Upper.StressChart.Circuit.a940]
  norm_num [gradient]
  ring

theorem e10_6 (z : Root.Vector) : gradient (chartMap z) 10 6 = v936 z := by
  rw [Affines.Upper.StressChart.Circuit.a936]
  norm_num [gradient]

theorem e10_7 (z : Root.Vector) : gradient (chartMap z) 10 7 = v936 z := by
  rw [Affines.Upper.StressChart.Circuit.a936]
  norm_num [gradient]

theorem e10_8 (z : Root.Vector) : gradient (chartMap z) 10 8 = v936 z := by
  rw [Affines.Upper.StressChart.Circuit.a936]
  norm_num [gradient]

theorem e10_9 (z : Root.Vector) : gradient (chartMap z) 10 9 = v936 z := by
  rw [Affines.Upper.StressChart.Circuit.a936]
  norm_num [gradient]

theorem e10_10 (z : Root.Vector) : gradient (chartMap z) 10 10 = v936 z := by
  rw [Affines.Upper.StressChart.Circuit.a936]
  norm_num [gradient]

theorem e10_11 (z : Root.Vector) : gradient (chartMap z) 10 11 = v936 z := by
  rw [Affines.Upper.StressChart.Circuit.a936]
  norm_num [gradient]

theorem e10_12 (z : Root.Vector) : gradient (chartMap z) 10 12 = v936 z := by
  rw [Affines.Upper.StressChart.Circuit.a936]
  norm_num [gradient]

theorem e10_13 (z : Root.Vector) : gradient (chartMap z) 10 13 = v936 z := by
  rw [Affines.Upper.StressChart.Circuit.a936]
  norm_num [gradient]

theorem e10_14 (z : Root.Vector) : gradient (chartMap z) 10 14 = v936 z := by
  rw [Affines.Upper.StressChart.Circuit.a936]
  norm_num [gradient]

theorem e10_15 (z : Root.Vector) : gradient (chartMap z) 10 15 = v940 z := by
  rw [Affines.Upper.StressChart.Circuit.a940]
  norm_num [gradient]
  ring

theorem e10_16 (z : Root.Vector) : gradient (chartMap z) 10 16 = v936 z := by
  rw [Affines.Upper.StressChart.Circuit.a936]
  norm_num [gradient]

theorem e10_17 (z : Root.Vector) : gradient (chartMap z) 10 17 = v936 z := by
  rw [Affines.Upper.StressChart.Circuit.a936]
  norm_num [gradient]

theorem e10_18 (z : Root.Vector) : gradient (chartMap z) 10 18 = v936 z := by
  rw [Affines.Upper.StressChart.Circuit.a936]
  norm_num [gradient]

theorem e10_19 (z : Root.Vector) : gradient (chartMap z) 10 19 = v936 z := by
  rw [Affines.Upper.StressChart.Circuit.a936]
  norm_num [gradient]

theorem e10_20 (z : Root.Vector) : gradient (chartMap z) 10 20 = v941 z := by
  rw [Affines.Upper.StressChart.Circuit.a941]
  norm_num [gradient]

theorem row10 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 10 j = (((Matrix.vecCons (v936 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v940 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v940 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v936 z) (Matrix.vecCons (v941 z) Matrix.vecEmpty))))))))))))))))))))) : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e10_0 z
  · exact e10_1 z
  · exact e10_2 z
  · exact e10_3 z
  · exact e10_4 z
  · exact e10_5 z
  · exact e10_6 z
  · exact e10_7 z
  · exact e10_8 z
  · exact e10_9 z
  · exact e10_10 z
  · exact e10_11 z
  · exact e10_12 z
  · exact e10_13 z
  · exact e10_14 z
  · exact e10_15 z
  · exact e10_16 z
  · exact e10_17 z
  · exact e10_18 z
  · exact e10_19 z
  · exact e10_20 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap gradient)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

theorem e11_0 (z : Root.Vector) : gradient (chartMap z) 11 0 = v947 z := by
  rw [Affines.Upper.StressChart.Circuit.a947]
  norm_num [gradient]

theorem e11_1 (z : Root.Vector) : gradient (chartMap z) 11 1 = v947 z := by
  rw [Affines.Upper.StressChart.Circuit.a947]
  norm_num [gradient]

theorem e11_2 (z : Root.Vector) : gradient (chartMap z) 11 2 = v947 z := by
  rw [Affines.Upper.StressChart.Circuit.a947]
  norm_num [gradient]

theorem e11_3 (z : Root.Vector) : gradient (chartMap z) 11 3 = v947 z := by
  rw [Affines.Upper.StressChart.Circuit.a947]
  norm_num [gradient]

theorem e11_4 (z : Root.Vector) : gradient (chartMap z) 11 4 = v947 z := by
  rw [Affines.Upper.StressChart.Circuit.a947]
  norm_num [gradient]

theorem e11_5 (z : Root.Vector) : gradient (chartMap z) 11 5 = v947 z := by
  rw [Affines.Upper.StressChart.Circuit.a947]
  norm_num [gradient]

theorem e11_6 (z : Root.Vector) : gradient (chartMap z) 11 6 = v950 z := by
  rw [Affines.Upper.StressChart.Circuit.a950]
  norm_num [gradient]
  ring

theorem e11_7 (z : Root.Vector) : gradient (chartMap z) 11 7 = v953 z := by
  rw [Affines.Upper.StressChart.Circuit.a953]
  norm_num [gradient]
  ring

theorem e11_8 (z : Root.Vector) : gradient (chartMap z) 11 8 = v947 z := by
  rw [Affines.Upper.StressChart.Circuit.a947]
  norm_num [gradient]

theorem e11_9 (z : Root.Vector) : gradient (chartMap z) 11 9 = v947 z := by
  rw [Affines.Upper.StressChart.Circuit.a947]
  norm_num [gradient]

theorem e11_10 (z : Root.Vector) : gradient (chartMap z) 11 10 = v947 z := by
  rw [Affines.Upper.StressChart.Circuit.a947]
  norm_num [gradient]

theorem e11_11 (z : Root.Vector) : gradient (chartMap z) 11 11 = v947 z := by
  rw [Affines.Upper.StressChart.Circuit.a947]
  norm_num [gradient]

theorem e11_12 (z : Root.Vector) : gradient (chartMap z) 11 12 = v947 z := by
  rw [Affines.Upper.StressChart.Circuit.a947]
  norm_num [gradient]

theorem e11_13 (z : Root.Vector) : gradient (chartMap z) 11 13 = v947 z := by
  rw [Affines.Upper.StressChart.Circuit.a947]
  norm_num [gradient]

theorem e11_14 (z : Root.Vector) : gradient (chartMap z) 11 14 = v947 z := by
  rw [Affines.Upper.StressChart.Circuit.a947]
  norm_num [gradient]

theorem e11_15 (z : Root.Vector) : gradient (chartMap z) 11 15 = v957 z := by
  rw [Affines.Upper.StressChart.Circuit.a957]
  norm_num [gradient]
  ring

theorem e11_16 (z : Root.Vector) : gradient (chartMap z) 11 16 = v947 z := by
  rw [Affines.Upper.StressChart.Circuit.a947]
  norm_num [gradient]

theorem e11_17 (z : Root.Vector) : gradient (chartMap z) 11 17 = v947 z := by
  rw [Affines.Upper.StressChart.Circuit.a947]
  norm_num [gradient]

theorem e11_18 (z : Root.Vector) : gradient (chartMap z) 11 18 = v947 z := by
  rw [Affines.Upper.StressChart.Circuit.a947]
  norm_num [gradient]

theorem e11_19 (z : Root.Vector) : gradient (chartMap z) 11 19 = v947 z := by
  rw [Affines.Upper.StressChart.Circuit.a947]
  norm_num [gradient]

theorem e11_20 (z : Root.Vector) : gradient (chartMap z) 11 20 = v958 z := by
  rw [Affines.Upper.StressChart.Circuit.a958]
  norm_num [gradient]

theorem row11 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 11 j = (((Matrix.vecCons (v947 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v950 z) (Matrix.vecCons (v953 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v957 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v947 z) (Matrix.vecCons (v958 z) Matrix.vecEmpty))))))))))))))))))))) : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e11_0 z
  · exact e11_1 z
  · exact e11_2 z
  · exact e11_3 z
  · exact e11_4 z
  · exact e11_5 z
  · exact e11_6 z
  · exact e11_7 z
  · exact e11_8 z
  · exact e11_9 z
  · exact e11_10 z
  · exact e11_11 z
  · exact e11_12 z
  · exact e11_13 z
  · exact e11_14 z
  · exact e11_15 z
  · exact e11_16 z
  · exact e11_17 z
  · exact e11_18 z
  · exact e11_19 z
  · exact e11_20 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap gradient)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

theorem e12_0 (z : Root.Vector) : gradient (chartMap z) 12 0 = v964 z := by
  rw [Affines.Upper.StressChart.Circuit.a964]
  norm_num [gradient]
  ring

theorem e12_1 (z : Root.Vector) : gradient (chartMap z) 12 1 = v968 z := by
  rw [Affines.Upper.StressChart.Circuit.a968]
  norm_num [gradient]

theorem e12_2 (z : Root.Vector) : gradient (chartMap z) 12 2 = v970 z := by
  rw [Affines.Upper.StressChart.Circuit.a970]
  norm_num [gradient]

theorem e12_3 (z : Root.Vector) : gradient (chartMap z) 12 3 = v970 z := by
  rw [Affines.Upper.StressChart.Circuit.a970]
  norm_num [gradient]

theorem e12_4 (z : Root.Vector) : gradient (chartMap z) 12 4 = v970 z := by
  rw [Affines.Upper.StressChart.Circuit.a970]
  norm_num [gradient]

theorem e12_5 (z : Root.Vector) : gradient (chartMap z) 12 5 = v970 z := by
  rw [Affines.Upper.StressChart.Circuit.a970]
  norm_num [gradient]

theorem e12_6 (z : Root.Vector) : gradient (chartMap z) 12 6 = v970 z := by
  rw [Affines.Upper.StressChart.Circuit.a970]
  norm_num [gradient]

theorem e12_7 (z : Root.Vector) : gradient (chartMap z) 12 7 = v970 z := by
  rw [Affines.Upper.StressChart.Circuit.a970]
  norm_num [gradient]

theorem e12_8 (z : Root.Vector) : gradient (chartMap z) 12 8 = v970 z := by
  rw [Affines.Upper.StressChart.Circuit.a970]
  norm_num [gradient]

theorem e12_9 (z : Root.Vector) : gradient (chartMap z) 12 9 = v970 z := by
  rw [Affines.Upper.StressChart.Circuit.a970]
  norm_num [gradient]

theorem e12_10 (z : Root.Vector) : gradient (chartMap z) 12 10 = v970 z := by
  rw [Affines.Upper.StressChart.Circuit.a970]
  norm_num [gradient]

theorem e12_11 (z : Root.Vector) : gradient (chartMap z) 12 11 = v970 z := by
  rw [Affines.Upper.StressChart.Circuit.a970]
  norm_num [gradient]

theorem e12_12 (z : Root.Vector) : gradient (chartMap z) 12 12 = v970 z := by
  rw [Affines.Upper.StressChart.Circuit.a970]
  norm_num [gradient]

theorem e12_13 (z : Root.Vector) : gradient (chartMap z) 12 13 = v970 z := by
  rw [Affines.Upper.StressChart.Circuit.a970]
  norm_num [gradient]

theorem e12_14 (z : Root.Vector) : gradient (chartMap z) 12 14 = v970 z := by
  rw [Affines.Upper.StressChart.Circuit.a970]
  norm_num [gradient]

theorem e12_15 (z : Root.Vector) : gradient (chartMap z) 12 15 = v970 z := by
  rw [Affines.Upper.StressChart.Circuit.a970]
  norm_num [gradient]

theorem e12_16 (z : Root.Vector) : gradient (chartMap z) 12 16 = v970 z := by
  rw [Affines.Upper.StressChart.Circuit.a970]
  norm_num [gradient]

theorem e12_17 (z : Root.Vector) : gradient (chartMap z) 12 17 = v970 z := by
  rw [Affines.Upper.StressChart.Circuit.a970]
  norm_num [gradient]

theorem e12_18 (z : Root.Vector) : gradient (chartMap z) 12 18 = v970 z := by
  rw [Affines.Upper.StressChart.Circuit.a970]
  norm_num [gradient]

theorem e12_19 (z : Root.Vector) : gradient (chartMap z) 12 19 = v970 z := by
  rw [Affines.Upper.StressChart.Circuit.a970]
  norm_num [gradient]

theorem e12_20 (z : Root.Vector) : gradient (chartMap z) 12 20 = v971 z := by
  rw [Affines.Upper.StressChart.Circuit.a971]
  norm_num [gradient]

theorem row12 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 12 j = (((Matrix.vecCons (v964 z) (Matrix.vecCons (v968 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v970 z) (Matrix.vecCons (v971 z) Matrix.vecEmpty))))))))))))))))))))) : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e12_0 z
  · exact e12_1 z
  · exact e12_2 z
  · exact e12_3 z
  · exact e12_4 z
  · exact e12_5 z
  · exact e12_6 z
  · exact e12_7 z
  · exact e12_8 z
  · exact e12_9 z
  · exact e12_10 z
  · exact e12_11 z
  · exact e12_12 z
  · exact e12_13 z
  · exact e12_14 z
  · exact e12_15 z
  · exact e12_16 z
  · exact e12_17 z
  · exact e12_18 z
  · exact e12_19 z
  · exact e12_20 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap gradient)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

theorem e13_0 (z : Root.Vector) : gradient (chartMap z) 13 0 = v981 z := by
  rw [Affines.Upper.StressChart.Circuit.a981]
  norm_num [gradient]
  ring

theorem e13_1 (z : Root.Vector) : gradient (chartMap z) 13 1 = v985 z := by
  rw [Affines.Upper.StressChart.Circuit.a985]
  norm_num [gradient]
  ring

theorem e13_2 (z : Root.Vector) : gradient (chartMap z) 13 2 = v987 z := by
  rw [Affines.Upper.StressChart.Circuit.a987]
  norm_num [gradient]

theorem e13_3 (z : Root.Vector) : gradient (chartMap z) 13 3 = v987 z := by
  rw [Affines.Upper.StressChart.Circuit.a987]
  norm_num [gradient]

theorem e13_4 (z : Root.Vector) : gradient (chartMap z) 13 4 = v987 z := by
  rw [Affines.Upper.StressChart.Circuit.a987]
  norm_num [gradient]

theorem e13_5 (z : Root.Vector) : gradient (chartMap z) 13 5 = v987 z := by
  rw [Affines.Upper.StressChart.Circuit.a987]
  norm_num [gradient]

theorem e13_6 (z : Root.Vector) : gradient (chartMap z) 13 6 = v987 z := by
  rw [Affines.Upper.StressChart.Circuit.a987]
  norm_num [gradient]

theorem e13_7 (z : Root.Vector) : gradient (chartMap z) 13 7 = v987 z := by
  rw [Affines.Upper.StressChart.Circuit.a987]
  norm_num [gradient]

theorem e13_8 (z : Root.Vector) : gradient (chartMap z) 13 8 = v987 z := by
  rw [Affines.Upper.StressChart.Circuit.a987]
  norm_num [gradient]

theorem e13_9 (z : Root.Vector) : gradient (chartMap z) 13 9 = v987 z := by
  rw [Affines.Upper.StressChart.Circuit.a987]
  norm_num [gradient]

theorem e13_10 (z : Root.Vector) : gradient (chartMap z) 13 10 = v987 z := by
  rw [Affines.Upper.StressChart.Circuit.a987]
  norm_num [gradient]

theorem e13_11 (z : Root.Vector) : gradient (chartMap z) 13 11 = v987 z := by
  rw [Affines.Upper.StressChart.Circuit.a987]
  norm_num [gradient]

theorem e13_12 (z : Root.Vector) : gradient (chartMap z) 13 12 = v987 z := by
  rw [Affines.Upper.StressChart.Circuit.a987]
  norm_num [gradient]

theorem e13_13 (z : Root.Vector) : gradient (chartMap z) 13 13 = v987 z := by
  rw [Affines.Upper.StressChart.Circuit.a987]
  norm_num [gradient]

theorem e13_14 (z : Root.Vector) : gradient (chartMap z) 13 14 = v987 z := by
  rw [Affines.Upper.StressChart.Circuit.a987]
  norm_num [gradient]

theorem e13_15 (z : Root.Vector) : gradient (chartMap z) 13 15 = v987 z := by
  rw [Affines.Upper.StressChart.Circuit.a987]
  norm_num [gradient]

theorem e13_16 (z : Root.Vector) : gradient (chartMap z) 13 16 = v990 z := by
  rw [Affines.Upper.StressChart.Circuit.a990]
  norm_num [gradient]
  ring

theorem e13_17 (z : Root.Vector) : gradient (chartMap z) 13 17 = v993 z := by
  rw [Affines.Upper.StressChart.Circuit.a993]
  norm_num [gradient]
  ring

theorem e13_18 (z : Root.Vector) : gradient (chartMap z) 13 18 = v987 z := by
  rw [Affines.Upper.StressChart.Circuit.a987]
  norm_num [gradient]

theorem e13_19 (z : Root.Vector) : gradient (chartMap z) 13 19 = v987 z := by
  rw [Affines.Upper.StressChart.Circuit.a987]
  norm_num [gradient]

theorem e13_20 (z : Root.Vector) : gradient (chartMap z) 13 20 = v994 z := by
  rw [Affines.Upper.StressChart.Circuit.a994]
  norm_num [gradient]

theorem row13 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 13 j = (((Matrix.vecCons (v981 z) (Matrix.vecCons (v985 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v990 z) (Matrix.vecCons (v993 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v987 z) (Matrix.vecCons (v994 z) Matrix.vecEmpty))))))))))))))))))))) : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e13_0 z
  · exact e13_1 z
  · exact e13_2 z
  · exact e13_3 z
  · exact e13_4 z
  · exact e13_5 z
  · exact e13_6 z
  · exact e13_7 z
  · exact e13_8 z
  · exact e13_9 z
  · exact e13_10 z
  · exact e13_11 z
  · exact e13_12 z
  · exact e13_13 z
  · exact e13_14 z
  · exact e13_15 z
  · exact e13_16 z
  · exact e13_17 z
  · exact e13_18 z
  · exact e13_19 z
  · exact e13_20 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap gradient)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

theorem e14_0 (z : Root.Vector) : gradient (chartMap z) 14 0 = v1000 z := by
  rw [Affines.Upper.StressChart.Circuit.a1000]
  norm_num [gradient]

theorem e14_1 (z : Root.Vector) : gradient (chartMap z) 14 1 = v1000 z := by
  rw [Affines.Upper.StressChart.Circuit.a1000]
  norm_num [gradient]

theorem e14_2 (z : Root.Vector) : gradient (chartMap z) 14 2 = v1003 z := by
  rw [Affines.Upper.StressChart.Circuit.a1003]
  norm_num [gradient]
  ring

theorem e14_3 (z : Root.Vector) : gradient (chartMap z) 14 3 = v1006 z := by
  rw [Affines.Upper.StressChart.Circuit.a1006]
  norm_num [gradient]
  ring

theorem e14_4 (z : Root.Vector) : gradient (chartMap z) 14 4 = v1000 z := by
  rw [Affines.Upper.StressChart.Circuit.a1000]
  norm_num [gradient]

theorem e14_5 (z : Root.Vector) : gradient (chartMap z) 14 5 = v1000 z := by
  rw [Affines.Upper.StressChart.Circuit.a1000]
  norm_num [gradient]

theorem e14_6 (z : Root.Vector) : gradient (chartMap z) 14 6 = v1000 z := by
  rw [Affines.Upper.StressChart.Circuit.a1000]
  norm_num [gradient]

theorem e14_7 (z : Root.Vector) : gradient (chartMap z) 14 7 = v1000 z := by
  rw [Affines.Upper.StressChart.Circuit.a1000]
  norm_num [gradient]

theorem e14_8 (z : Root.Vector) : gradient (chartMap z) 14 8 = v1000 z := by
  rw [Affines.Upper.StressChart.Circuit.a1000]
  norm_num [gradient]

theorem e14_9 (z : Root.Vector) : gradient (chartMap z) 14 9 = v1000 z := by
  rw [Affines.Upper.StressChart.Circuit.a1000]
  norm_num [gradient]

theorem e14_10 (z : Root.Vector) : gradient (chartMap z) 14 10 = v1000 z := by
  rw [Affines.Upper.StressChart.Circuit.a1000]
  norm_num [gradient]

theorem e14_11 (z : Root.Vector) : gradient (chartMap z) 14 11 = v1000 z := by
  rw [Affines.Upper.StressChart.Circuit.a1000]
  norm_num [gradient]

theorem e14_12 (z : Root.Vector) : gradient (chartMap z) 14 12 = v1000 z := by
  rw [Affines.Upper.StressChart.Circuit.a1000]
  norm_num [gradient]

theorem e14_13 (z : Root.Vector) : gradient (chartMap z) 14 13 = v1000 z := by
  rw [Affines.Upper.StressChart.Circuit.a1000]
  norm_num [gradient]

theorem e14_14 (z : Root.Vector) : gradient (chartMap z) 14 14 = v1000 z := by
  rw [Affines.Upper.StressChart.Circuit.a1000]
  norm_num [gradient]

theorem e14_15 (z : Root.Vector) : gradient (chartMap z) 14 15 = v1000 z := by
  rw [Affines.Upper.StressChart.Circuit.a1000]
  norm_num [gradient]

theorem e14_16 (z : Root.Vector) : gradient (chartMap z) 14 16 = v1009 z := by
  rw [Affines.Upper.StressChart.Circuit.a1009]
  norm_num [gradient]
  ring

theorem e14_17 (z : Root.Vector) : gradient (chartMap z) 14 17 = v1006 z := by
  rw [Affines.Upper.StressChart.Circuit.a1006]
  norm_num [gradient]
  ring

theorem e14_18 (z : Root.Vector) : gradient (chartMap z) 14 18 = v1000 z := by
  rw [Affines.Upper.StressChart.Circuit.a1000]
  norm_num [gradient]

theorem e14_19 (z : Root.Vector) : gradient (chartMap z) 14 19 = v1000 z := by
  rw [Affines.Upper.StressChart.Circuit.a1000]
  norm_num [gradient]

theorem e14_20 (z : Root.Vector) : gradient (chartMap z) 14 20 = v1010 z := by
  rw [Affines.Upper.StressChart.Circuit.a1010]
  norm_num [gradient]

theorem row14 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 14 j = (((Matrix.vecCons (v1000 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1003 z) (Matrix.vecCons (v1006 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1009 z) (Matrix.vecCons (v1006 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1000 z) (Matrix.vecCons (v1010 z) Matrix.vecEmpty))))))))))))))))))))) : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e14_0 z
  · exact e14_1 z
  · exact e14_2 z
  · exact e14_3 z
  · exact e14_4 z
  · exact e14_5 z
  · exact e14_6 z
  · exact e14_7 z
  · exact e14_8 z
  · exact e14_9 z
  · exact e14_10 z
  · exact e14_11 z
  · exact e14_12 z
  · exact e14_13 z
  · exact e14_14 z
  · exact e14_15 z
  · exact e14_16 z
  · exact e14_17 z
  · exact e14_18 z
  · exact e14_19 z
  · exact e14_20 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap gradient)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

theorem e15_0 (z : Root.Vector) : gradient (chartMap z) 15 0 = v1021 z := by
  rw [Affines.Upper.StressChart.Circuit.a1021]
  norm_num [gradient]

theorem e15_1 (z : Root.Vector) : gradient (chartMap z) 15 1 = v1021 z := by
  rw [Affines.Upper.StressChart.Circuit.a1021]
  norm_num [gradient]

theorem e15_2 (z : Root.Vector) : gradient (chartMap z) 15 2 = v1024 z := by
  rw [Affines.Upper.StressChart.Circuit.a1024]
  norm_num [gradient]
  ring

theorem e15_3 (z : Root.Vector) : gradient (chartMap z) 15 3 = v1027 z := by
  rw [Affines.Upper.StressChart.Circuit.a1027]
  norm_num [gradient]
  ring

theorem e15_4 (z : Root.Vector) : gradient (chartMap z) 15 4 = v1021 z := by
  rw [Affines.Upper.StressChart.Circuit.a1021]
  norm_num [gradient]

theorem e15_5 (z : Root.Vector) : gradient (chartMap z) 15 5 = v1021 z := by
  rw [Affines.Upper.StressChart.Circuit.a1021]
  norm_num [gradient]

theorem e15_6 (z : Root.Vector) : gradient (chartMap z) 15 6 = v1021 z := by
  rw [Affines.Upper.StressChart.Circuit.a1021]
  norm_num [gradient]

theorem e15_7 (z : Root.Vector) : gradient (chartMap z) 15 7 = v1021 z := by
  rw [Affines.Upper.StressChart.Circuit.a1021]
  norm_num [gradient]

theorem e15_8 (z : Root.Vector) : gradient (chartMap z) 15 8 = v1021 z := by
  rw [Affines.Upper.StressChart.Circuit.a1021]
  norm_num [gradient]

theorem e15_9 (z : Root.Vector) : gradient (chartMap z) 15 9 = v1021 z := by
  rw [Affines.Upper.StressChart.Circuit.a1021]
  norm_num [gradient]

theorem e15_10 (z : Root.Vector) : gradient (chartMap z) 15 10 = v1021 z := by
  rw [Affines.Upper.StressChart.Circuit.a1021]
  norm_num [gradient]

theorem e15_11 (z : Root.Vector) : gradient (chartMap z) 15 11 = v1021 z := by
  rw [Affines.Upper.StressChart.Circuit.a1021]
  norm_num [gradient]

theorem e15_12 (z : Root.Vector) : gradient (chartMap z) 15 12 = v1021 z := by
  rw [Affines.Upper.StressChart.Circuit.a1021]
  norm_num [gradient]

theorem e15_13 (z : Root.Vector) : gradient (chartMap z) 15 13 = v1021 z := by
  rw [Affines.Upper.StressChart.Circuit.a1021]
  norm_num [gradient]

theorem e15_14 (z : Root.Vector) : gradient (chartMap z) 15 14 = v1021 z := by
  rw [Affines.Upper.StressChart.Circuit.a1021]
  norm_num [gradient]

theorem e15_15 (z : Root.Vector) : gradient (chartMap z) 15 15 = v1021 z := by
  rw [Affines.Upper.StressChart.Circuit.a1021]
  norm_num [gradient]

theorem e15_16 (z : Root.Vector) : gradient (chartMap z) 15 16 = v1021 z := by
  rw [Affines.Upper.StressChart.Circuit.a1021]
  norm_num [gradient]

theorem e15_17 (z : Root.Vector) : gradient (chartMap z) 15 17 = v1021 z := by
  rw [Affines.Upper.StressChart.Circuit.a1021]
  norm_num [gradient]

theorem e15_18 (z : Root.Vector) : gradient (chartMap z) 15 18 = v1030 z := by
  rw [Affines.Upper.StressChart.Circuit.a1030]
  norm_num [gradient]
  ring

theorem e15_19 (z : Root.Vector) : gradient (chartMap z) 15 19 = v1033 z := by
  rw [Affines.Upper.StressChart.Circuit.a1033]
  norm_num [gradient]
  ring

theorem e15_20 (z : Root.Vector) : gradient (chartMap z) 15 20 = v1034 z := by
  rw [Affines.Upper.StressChart.Circuit.a1034]
  norm_num [gradient]

theorem row15 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 15 j = (((Matrix.vecCons (v1021 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1024 z) (Matrix.vecCons (v1027 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1021 z) (Matrix.vecCons (v1030 z) (Matrix.vecCons (v1033 z) (Matrix.vecCons (v1034 z) Matrix.vecEmpty))))))))))))))))))))) : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e15_0 z
  · exact e15_1 z
  · exact e15_2 z
  · exact e15_3 z
  · exact e15_4 z
  · exact e15_5 z
  · exact e15_6 z
  · exact e15_7 z
  · exact e15_8 z
  · exact e15_9 z
  · exact e15_10 z
  · exact e15_11 z
  · exact e15_12 z
  · exact e15_13 z
  · exact e15_14 z
  · exact e15_15 z
  · exact e15_16 z
  · exact e15_17 z
  · exact e15_18 z
  · exact e15_19 z
  · exact e15_20 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap gradient)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

theorem e16_0 (z : Root.Vector) : gradient (chartMap z) 16 0 = v1040 z := by
  rw [Affines.Upper.StressChart.Circuit.a1040]
  norm_num [gradient]

theorem e16_1 (z : Root.Vector) : gradient (chartMap z) 16 1 = v1040 z := by
  rw [Affines.Upper.StressChart.Circuit.a1040]
  norm_num [gradient]

theorem e16_2 (z : Root.Vector) : gradient (chartMap z) 16 2 = v1040 z := by
  rw [Affines.Upper.StressChart.Circuit.a1040]
  norm_num [gradient]

theorem e16_3 (z : Root.Vector) : gradient (chartMap z) 16 3 = v1040 z := by
  rw [Affines.Upper.StressChart.Circuit.a1040]
  norm_num [gradient]

theorem e16_4 (z : Root.Vector) : gradient (chartMap z) 16 4 = v1044 z := by
  rw [Affines.Upper.StressChart.Circuit.a1044]
  norm_num [gradient]
  ring

theorem e16_5 (z : Root.Vector) : gradient (chartMap z) 16 5 = v1040 z := by
  rw [Affines.Upper.StressChart.Circuit.a1040]
  norm_num [gradient]

theorem e16_6 (z : Root.Vector) : gradient (chartMap z) 16 6 = v1040 z := by
  rw [Affines.Upper.StressChart.Circuit.a1040]
  norm_num [gradient]

theorem e16_7 (z : Root.Vector) : gradient (chartMap z) 16 7 = v1040 z := by
  rw [Affines.Upper.StressChart.Circuit.a1040]
  norm_num [gradient]

theorem e16_8 (z : Root.Vector) : gradient (chartMap z) 16 8 = v1040 z := by
  rw [Affines.Upper.StressChart.Circuit.a1040]
  norm_num [gradient]

theorem e16_9 (z : Root.Vector) : gradient (chartMap z) 16 9 = v1040 z := by
  rw [Affines.Upper.StressChart.Circuit.a1040]
  norm_num [gradient]

theorem e16_10 (z : Root.Vector) : gradient (chartMap z) 16 10 = v1040 z := by
  rw [Affines.Upper.StressChart.Circuit.a1040]
  norm_num [gradient]

theorem e16_11 (z : Root.Vector) : gradient (chartMap z) 16 11 = v1040 z := by
  rw [Affines.Upper.StressChart.Circuit.a1040]
  norm_num [gradient]

theorem e16_12 (z : Root.Vector) : gradient (chartMap z) 16 12 = v1040 z := by
  rw [Affines.Upper.StressChart.Circuit.a1040]
  norm_num [gradient]

theorem e16_13 (z : Root.Vector) : gradient (chartMap z) 16 13 = v1040 z := by
  rw [Affines.Upper.StressChart.Circuit.a1040]
  norm_num [gradient]

theorem e16_14 (z : Root.Vector) : gradient (chartMap z) 16 14 = v1040 z := by
  rw [Affines.Upper.StressChart.Circuit.a1040]
  norm_num [gradient]

theorem e16_15 (z : Root.Vector) : gradient (chartMap z) 16 15 = v1040 z := by
  rw [Affines.Upper.StressChart.Circuit.a1040]
  norm_num [gradient]

theorem e16_16 (z : Root.Vector) : gradient (chartMap z) 16 16 = v1040 z := by
  rw [Affines.Upper.StressChart.Circuit.a1040]
  norm_num [gradient]

theorem e16_17 (z : Root.Vector) : gradient (chartMap z) 16 17 = v1040 z := by
  rw [Affines.Upper.StressChart.Circuit.a1040]
  norm_num [gradient]

theorem e16_18 (z : Root.Vector) : gradient (chartMap z) 16 18 = v1047 z := by
  rw [Affines.Upper.StressChart.Circuit.a1047]
  norm_num [gradient]
  ring

theorem e16_19 (z : Root.Vector) : gradient (chartMap z) 16 19 = v1050 z := by
  rw [Affines.Upper.StressChart.Circuit.a1050]
  norm_num [gradient]
  ring

theorem e16_20 (z : Root.Vector) : gradient (chartMap z) 16 20 = v1051 z := by
  rw [Affines.Upper.StressChart.Circuit.a1051]
  norm_num [gradient]

theorem row16 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 16 j = (((Matrix.vecCons (v1040 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1044 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1040 z) (Matrix.vecCons (v1047 z) (Matrix.vecCons (v1050 z) (Matrix.vecCons (v1051 z) Matrix.vecEmpty))))))))))))))))))))) : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e16_0 z
  · exact e16_1 z
  · exact e16_2 z
  · exact e16_3 z
  · exact e16_4 z
  · exact e16_5 z
  · exact e16_6 z
  · exact e16_7 z
  · exact e16_8 z
  · exact e16_9 z
  · exact e16_10 z
  · exact e16_11 z
  · exact e16_12 z
  · exact e16_13 z
  · exact e16_14 z
  · exact e16_15 z
  · exact e16_16 z
  · exact e16_17 z
  · exact e16_18 z
  · exact e16_19 z
  · exact e16_20 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap gradient)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

theorem e17_0 (z : Root.Vector) : gradient (chartMap z) 17 0 = v1055 z := by
  rw [Affines.Upper.StressChart.Circuit.a1055]
  norm_num [gradient]

theorem e17_1 (z : Root.Vector) : gradient (chartMap z) 17 1 = v1055 z := by
  rw [Affines.Upper.StressChart.Circuit.a1055]
  norm_num [gradient]

theorem e17_2 (z : Root.Vector) : gradient (chartMap z) 17 2 = v1055 z := by
  rw [Affines.Upper.StressChart.Circuit.a1055]
  norm_num [gradient]

theorem e17_3 (z : Root.Vector) : gradient (chartMap z) 17 3 = v1055 z := by
  rw [Affines.Upper.StressChart.Circuit.a1055]
  norm_num [gradient]

theorem e17_4 (z : Root.Vector) : gradient (chartMap z) 17 4 = v1055 z := by
  rw [Affines.Upper.StressChart.Circuit.a1055]
  norm_num [gradient]

theorem e17_5 (z : Root.Vector) : gradient (chartMap z) 17 5 = v1055 z := by
  rw [Affines.Upper.StressChart.Circuit.a1055]
  norm_num [gradient]

theorem e17_6 (z : Root.Vector) : gradient (chartMap z) 17 6 = v1055 z := by
  rw [Affines.Upper.StressChart.Circuit.a1055]
  norm_num [gradient]

theorem e17_7 (z : Root.Vector) : gradient (chartMap z) 17 7 = v1055 z := by
  rw [Affines.Upper.StressChart.Circuit.a1055]
  norm_num [gradient]

theorem e17_8 (z : Root.Vector) : gradient (chartMap z) 17 8 = v1055 z := by
  rw [Affines.Upper.StressChart.Circuit.a1055]
  norm_num [gradient]

theorem e17_9 (z : Root.Vector) : gradient (chartMap z) 17 9 = v1055 z := by
  rw [Affines.Upper.StressChart.Circuit.a1055]
  norm_num [gradient]

theorem e17_10 (z : Root.Vector) : gradient (chartMap z) 17 10 = v1055 z := by
  rw [Affines.Upper.StressChart.Circuit.a1055]
  norm_num [gradient]

theorem e17_11 (z : Root.Vector) : gradient (chartMap z) 17 11 = v1055 z := by
  rw [Affines.Upper.StressChart.Circuit.a1055]
  norm_num [gradient]

theorem e17_12 (z : Root.Vector) : gradient (chartMap z) 17 12 = v1055 z := by
  rw [Affines.Upper.StressChart.Circuit.a1055]
  norm_num [gradient]

theorem e17_13 (z : Root.Vector) : gradient (chartMap z) 17 13 = v1055 z := by
  rw [Affines.Upper.StressChart.Circuit.a1055]
  norm_num [gradient]

theorem e17_14 (z : Root.Vector) : gradient (chartMap z) 17 14 = v1055 z := by
  rw [Affines.Upper.StressChart.Circuit.a1055]
  norm_num [gradient]

theorem e17_15 (z : Root.Vector) : gradient (chartMap z) 17 15 = v1055 z := by
  rw [Affines.Upper.StressChart.Circuit.a1055]
  norm_num [gradient]

theorem e17_16 (z : Root.Vector) : gradient (chartMap z) 17 16 = v1058 z := by
  rw [Affines.Upper.StressChart.Circuit.a1058]
  norm_num [gradient]

theorem e17_17 (z : Root.Vector) : gradient (chartMap z) 17 17 = v1061 z := by
  rw [Affines.Upper.StressChart.Circuit.a1061]
  norm_num [gradient]

theorem e17_18 (z : Root.Vector) : gradient (chartMap z) 17 18 = v1055 z := by
  rw [Affines.Upper.StressChart.Circuit.a1055]
  norm_num [gradient]

theorem e17_19 (z : Root.Vector) : gradient (chartMap z) 17 19 = v1055 z := by
  rw [Affines.Upper.StressChart.Circuit.a1055]
  norm_num [gradient]

theorem e17_20 (z : Root.Vector) : gradient (chartMap z) 17 20 = v1055 z := by
  rw [Affines.Upper.StressChart.Circuit.a1055]
  norm_num [gradient]

theorem row17 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 17 j = (((Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1058 z) (Matrix.vecCons (v1061 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) (Matrix.vecCons (v1055 z) Matrix.vecEmpty))))))))))))))))))))) : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e17_0 z
  · exact e17_1 z
  · exact e17_2 z
  · exact e17_3 z
  · exact e17_4 z
  · exact e17_5 z
  · exact e17_6 z
  · exact e17_7 z
  · exact e17_8 z
  · exact e17_9 z
  · exact e17_10 z
  · exact e17_11 z
  · exact e17_12 z
  · exact e17_13 z
  · exact e17_14 z
  · exact e17_15 z
  · exact e17_16 z
  · exact e17_17 z
  · exact e17_18 z
  · exact e17_19 z
  · exact e17_20 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart (chartMap gradient)

open DiskCovering.N27.Lower.Candidate.Stress.Upper.StressChart.Circuit Derivatives.Upper.StressChart.Circuit Links.Upper.StressChart.Circuit Circuit.Upper.StressChart Bounds.Upper.StressChart.Circuit Checks.Upper.StressChart.Circuit Rows.Upper.StressChart.Circuit
open scoped Matrix BigOperators

theorem e18_0 (z : Root.Vector) : gradient (chartMap z) 18 0 = v1065 z := by
  rw [Affines.Upper.StressChart.Circuit.a1065]
  norm_num [gradient]

theorem e18_1 (z : Root.Vector) : gradient (chartMap z) 18 1 = v1065 z := by
  rw [Affines.Upper.StressChart.Circuit.a1065]
  norm_num [gradient]

theorem e18_2 (z : Root.Vector) : gradient (chartMap z) 18 2 = v1065 z := by
  rw [Affines.Upper.StressChart.Circuit.a1065]
  norm_num [gradient]

theorem e18_3 (z : Root.Vector) : gradient (chartMap z) 18 3 = v1065 z := by
  rw [Affines.Upper.StressChart.Circuit.a1065]
  norm_num [gradient]

theorem e18_4 (z : Root.Vector) : gradient (chartMap z) 18 4 = v1065 z := by
  rw [Affines.Upper.StressChart.Circuit.a1065]
  norm_num [gradient]

theorem e18_5 (z : Root.Vector) : gradient (chartMap z) 18 5 = v1065 z := by
  rw [Affines.Upper.StressChart.Circuit.a1065]
  norm_num [gradient]

theorem e18_6 (z : Root.Vector) : gradient (chartMap z) 18 6 = v1065 z := by
  rw [Affines.Upper.StressChart.Circuit.a1065]
  norm_num [gradient]

theorem e18_7 (z : Root.Vector) : gradient (chartMap z) 18 7 = v1065 z := by
  rw [Affines.Upper.StressChart.Circuit.a1065]
  norm_num [gradient]

theorem e18_8 (z : Root.Vector) : gradient (chartMap z) 18 8 = v1065 z := by
  rw [Affines.Upper.StressChart.Circuit.a1065]
  norm_num [gradient]

theorem e18_9 (z : Root.Vector) : gradient (chartMap z) 18 9 = v1065 z := by
  rw [Affines.Upper.StressChart.Circuit.a1065]
  norm_num [gradient]

theorem e18_10 (z : Root.Vector) : gradient (chartMap z) 18 10 = v1065 z := by
  rw [Affines.Upper.StressChart.Circuit.a1065]
  norm_num [gradient]

theorem e18_11 (z : Root.Vector) : gradient (chartMap z) 18 11 = v1065 z := by
  rw [Affines.Upper.StressChart.Circuit.a1065]
  norm_num [gradient]

theorem e18_12 (z : Root.Vector) : gradient (chartMap z) 18 12 = v1065 z := by
  rw [Affines.Upper.StressChart.Circuit.a1065]
  norm_num [gradient]

theorem e18_13 (z : Root.Vector) : gradient (chartMap z) 18 13 = v1065 z := by
  rw [Affines.Upper.StressChart.Circuit.a1065]
  norm_num [gradient]

theorem e18_14 (z : Root.Vector) : gradient (chartMap z) 18 14 = v1065 z := by
  rw [Affines.Upper.StressChart.Circuit.a1065]
  norm_num [gradient]

theorem e18_15 (z : Root.Vector) : gradient (chartMap z) 18 15 = v1065 z := by
  rw [Affines.Upper.StressChart.Circuit.a1065]
  norm_num [gradient]

theorem e18_16 (z : Root.Vector) : gradient (chartMap z) 18 16 = v1065 z := by
  rw [Affines.Upper.StressChart.Circuit.a1065]
  norm_num [gradient]

theorem e18_17 (z : Root.Vector) : gradient (chartMap z) 18 17 = v1065 z := by
  rw [Affines.Upper.StressChart.Circuit.a1065]
  norm_num [gradient]

theorem e18_18 (z : Root.Vector) : gradient (chartMap z) 18 18 = v1068 z := by
  rw [Affines.Upper.StressChart.Circuit.a1068]
  norm_num [gradient]

theorem e18_19 (z : Root.Vector) : gradient (chartMap z) 18 19 = v1071 z := by
  rw [Affines.Upper.StressChart.Circuit.a1071]
  norm_num [gradient]

theorem e18_20 (z : Root.Vector) : gradient (chartMap z) 18 20 = v1065 z := by
  rw [Affines.Upper.StressChart.Circuit.a1065]
  norm_num [gradient]

theorem row18 (z : Root.Vector) (j : Fin 21) :
    gradient (chartMap z) 18 j = (((Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1065 z) (Matrix.vecCons (v1068 z) (Matrix.vecCons (v1071 z) (Matrix.vecCons (v1065 z) Matrix.vecEmpty))))))))))))))))))))) : Fin 21 → ℝ) j) := by
  fin_cases j
  · exact e18_0 z
  · exact e18_1 z
  · exact e18_2 z
  · exact e18_3 z
  · exact e18_4 z
  · exact e18_5 z
  · exact e18_6 z
  · exact e18_7 z
  · exact e18_8 z
  · exact e18_9 z
  · exact e18_10 z
  · exact e18_11 z
  · exact e18_12 z
  · exact e18_13 z
  · exact e18_14 z
  · exact e18_15 z
  · exact e18_16 z
  · exact e18_17 z
  · exact e18_18 z
  · exact e18_19 z
  · exact e18_20 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Gradient.Upper.StressChart.GradientRows
end
