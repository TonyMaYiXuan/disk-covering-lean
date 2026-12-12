module

public import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

namespace DiskCovering.N23.Root

/-- The comparison threshold belongs to the small-radius variable. -/
def upperRadiusQ : ℚ := 249953777 / 10^9
noncomputable def U : ℝ := (upperRadiusQ : ℝ)

/-- Fractions of a complete turn, not angles in radians. -/
def gapCap : ℚ := 804154286 / 10^10
def candidateAngleCap : ℚ := 804307 / 10^7
def areaLowerFloor : ℚ := 3013353 / 10^6

theorem U_pos : 0 < U := by norm_num [U, upperRadiusQ]
theorem U_lt_quarter : U < 1 / 4 := by norm_num [U, upperRadiusQ]
theorem U_lt_third : U < 1 / 3 := by norm_num [U, upperRadiusQ]
theorem U_lt_half : U < 1 / 2 := by norm_num [U, upperRadiusQ]

theorem gapCap_pos : (0 : ℝ) < (gapCap : ℝ) := by norm_num [gapCap]
theorem gapCap_lt_twelfth : (gapCap : ℝ) < 1 / 12 := by norm_num [gapCap]
theorem gapCap_gt_thirteenth : (1 : ℝ) / 13 < (gapCap : ℝ) := by
  norm_num [gapCap]
theorem gapCap_le_candidateAngleCap : gapCap ≤ candidateAngleCap := by
  norm_num [gapCap, candidateAngleCap]

/-- Independent of the root or of any proposed contact graph. -/
def boundarySineLo : ℚ := 12497689004818739 / 50000000000000000
def boundarySineHi : ℚ := 249953780096374781 / 10^18

theorem boundary_sine_check :
    Exact.Interval.RationalTrig.checkSinTurn (gapCap / 2) boundarySineLo boundarySineHi = true := by
  decide +kernel

end DiskCovering.N23.Root
