module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case17
meta import DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.Values.Case17

@[expose] public section

/-! Finite expression and inverse-trigonometric gates, separated from
the continuous maximum and stationary-point proofs. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.ValueChecks.Case17
open Values.Case17 (farCeiling farValueCertificates nearCeiling nearValueCertificates)
open Data.Case17 (farCover farEndpoint nearCover shallowHi shallowLo)
open DiskCovering.N23.Lower.Residual.R1.FiveRootIntervalSource DiskCovering.N23.Lower.Residual.R1.FiveRootPeakSource

theorem near_values_checked :
    checkList (nearExpression shallowHi) nearCeiling
      (rootInputs lowerEndpoint (shallowHi+2) nearCover) nearValueCertificates = true := by
  native_decide

theorem far_values_checked :
    checkList (farExpression shallowLo) farCeiling
      (rootInputs lowerEndpoint farEndpoint farCover) farValueCertificates = true := by
  native_decide

theorem ceiling_checked : constantPrice+nearCeiling+farCeiling < 99984/100000 := by
  decide +kernel

theorem shallow_bounds_checked :
    (1 : ℚ) ≤ shallowLo ∧ shallowLo ≤ shallowHi ∧ shallowHi ≤ 3/2 := by
  decide +kernel

theorem far_endpoint_checked : 0 ≤ farEndpoint ∧ farEndpoint ≤ 31/8 ∧
    comparisonScale^2-1 ≤ farEndpoint^2 := by
  decide +kernel

end DiskCovering.N23.Lower.Residual.R1.FiveRootPeaks.ValueChecks.Case17
