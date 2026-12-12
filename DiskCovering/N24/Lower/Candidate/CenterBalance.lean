module

public import DiskCovering.N24.Lower.Candidate.CenterBalance.CenterComponents00
public import DiskCovering.N24.Lower.Candidate.CenterBalance.CenterComponents05
public import DiskCovering.N24.Lower.Candidate.CenterBalance.CenterComponents10
public import DiskCovering.N24.Lower.Candidate.CenterBalance.CenterComponents15
public import DiskCovering.N24.Lower.Candidate.CenterBalance.CenterComponents20

/-! Equilibrium at the 23 free centers and the resulting lower bound. -/

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate
open DiskCovering.N24.Lower.Candidate.CenterBalance (center_0_0 center_0_1 center_10_0 center_10_1 center_11_0 center_11_1 center_12_0 center_12_1 center_13_0 center_13_1 center_14_0 center_14_1 center_15_0 center_15_1 center_16_0 center_16_1 center_17_0 center_17_1 center_18_0 center_18_1 center_19_0 center_19_1 center_1_0 center_1_1 center_20_0 center_20_1 center_21_0 center_21_1 center_22_0 center_22_1 center_23_0 center_23_1 center_3_0 center_3_1 center_4_0 center_4_1 center_5_0 center_5_1 center_6_0 center_6_1 center_7_0 center_7_1 center_8_0 center_8_1 center_9_0 center_9_1)
open DiskCovering.N24.Lower.Candidate.VirtualWork
open scoped BigOperators
noncomputable section

theorem centers_equilibrium : CenterEquilibrium := by
  intro i
  fin_cases i
  · exact Prod.ext center_0_0 center_0_1
  · exact Prod.ext center_1_0 center_1_1
  · exact Prod.ext center_3_0 center_3_1
  · exact Prod.ext center_4_0 center_4_1
  · exact Prod.ext center_5_0 center_5_1
  · exact Prod.ext center_6_0 center_6_1
  · exact Prod.ext center_7_0 center_7_1
  · exact Prod.ext center_8_0 center_8_1
  · exact Prod.ext center_9_0 center_9_1
  · exact Prod.ext center_10_0 center_10_1
  · exact Prod.ext center_11_0 center_11_1
  · exact Prod.ext center_12_0 center_12_1
  · exact Prod.ext center_13_0 center_13_1
  · exact Prod.ext center_14_0 center_14_1
  · exact Prod.ext center_15_0 center_15_1
  · exact Prod.ext center_16_0 center_16_1
  · exact Prod.ext center_17_0 center_17_1
  · exact Prod.ext center_18_0 center_18_1
  · exact Prod.ext center_19_0 center_19_1
  · exact Prod.ext center_20_0 center_20_1
  · exact Prod.ext center_21_0 center_21_1
  · exact Prod.ext center_22_0 center_22_1
  · exact Prod.ext center_23_0 center_23_1

theorem lower_of_simplex (analytic : WholeSimplex exactResponse) {ρ : ℝ} (z : Physical ρ) : radius ≤ ρ :=
  lower_of_centers centers_equilibrium analytic z

end
end DiskCovering.N24.Lower.Candidate
