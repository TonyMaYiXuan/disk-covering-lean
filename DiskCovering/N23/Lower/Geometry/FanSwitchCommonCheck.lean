module

public import DiskCovering.N23.Lower.Geometry.FanSwitchCommonData
public import DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceCertificate
meta import DiskCovering.N23.Lower.Geometry.FanSwitchCommonData

@[expose] public section

namespace DiskCovering.N23.Geometry.FanSwitchCommonCheck
open SupportCapacity DiskCovering.Interval FanSwitchCommonData

theorem normal_checked : EarPriceCertificate.check normal = true := by native_decide
theorem repeated_checked : RepeatedNormalPointCertificate.check repeated = true := by native_decide
theorem repeated_gate : repeated.bound+(123/100)*repeated.anchor+
    (mulBounds (subBounds (pointBounds (123/100))
      (RepeatedNormalPriceCertificate.negativeSlope repeated))
      ⟨-repeated.anchor,gapCap-repeated.anchor⟩).hi ≤ repeatedCost := by native_decide

end DiskCovering.N23.Geometry.FanSwitchCommonCheck
