module

public import DiskCovering.N23.Lower.Geometry.SharedShadowRepeatedData
meta import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate
meta import DiskCovering.N23.Lower.Geometry.SharedShadowRepeatedData
meta import DiskCovering.N23.Root.Constants

@[expose] public section

/-! Only the original exact point checkers and rational arithmetic. -/
namespace DiskCovering.N23.Lower.Geometry.SharedShadowRepeatedCheck
open Root (gapCap upperRadiusQ)
open Energy.SupportCapacity Exact.Interval DiskCovering.N23.Lower.Geometry.SharedShadowRepeatedData

theorem normal_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check normal = true := by
  native_decide

theorem portNormal_checked :
    Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap portNormal = true := by
  native_decide

theorem portWide_checked :
    Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap portWide = true := by
  native_decide

theorem port_gate : portNormal.price+portWide.price = 4*price ∧
    portNormal.intercept+portWide.intercept ≤ 4*portCost := by
  norm_num [portNormal,portWide,price,portCost]

theorem repeated_checked : DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.check repeated = true := by
  native_decide

theorem repeated_gate : repeated.bound+price*repeated.anchor+
    (mulBounds (subBounds (pointBounds price)
      (DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceCertificate.negativeSlope repeated))
      ⟨-repeated.anchor,gapCap-repeated.anchor⟩).hi ≤ repeatedCost := by
  native_decide

theorem budget_checked :
    4*normalCost+2*portCost+repeatedCost+(3/2)*eta+
      eta^2/(16*(8/125))+price*(7*gapCap-1) < 999/1000 := by
  norm_num [normalCost,portCost,repeatedCost,eta,price,gapCap]

end DiskCovering.N23.Lower.Geometry.SharedShadowRepeatedCheck
