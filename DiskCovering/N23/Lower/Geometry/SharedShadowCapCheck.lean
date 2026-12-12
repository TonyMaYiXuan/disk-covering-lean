module

public import DiskCovering.N23.Lower.Geometry.SharedShadowCapData
meta import DiskCovering.N23.Lower.Geometry.SharedShadowCapData

@[expose] public section

/-! Finite rational gates, separate from all new continuous proofs. -/
namespace DiskCovering.N23.Lower.Geometry.SharedShadowCapCheck
open Root (gapCap upperRadiusQ)
open Energy.SupportCapacity Exact.Interval DiskCovering.N23.Lower.Geometry.SharedShadowCapData DiskCovering.N23.Lower.Geometry.OneCapPriceCertificate

theorem normal_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap normal = true := by
  native_decide

theorem portNormal_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap portNormal = true := by
  native_decide

theorem portWide_checked : Energy.SupportCapacity.TangentCertificate.check upperRadiusQ gapCap portWide = true := by
  native_decide

theorem normalCap_checked : capCheck normalCap = true := by
  native_decide

theorem normal_allowance_gate :
    normalCap.normal.anchor/2+normalCap.beta+normalAllowancePrice*normalCap.normal.anchor+
      (mulBounds
        (addBounds (pointBounds normalAllowancePrice)
          (subBounds (pointBounds (1/2)) (capNegative normalCap)))
        ⟨-normalCap.normal.anchor,gapCap-normalCap.normal.anchor⟩).hi ≤ normalAllowanceCost := by
  native_decide

theorem portCap_checked : capCheck portCap = true := by
  native_decide

theorem port_allowance_gate :
    portCap.normal.anchor/2+portCap.beta+portAllowancePrice*portCap.normal.anchor+
      (mulBounds
        (addBounds (pointBounds portAllowancePrice)
          (subBounds (pointBounds (1/2)) (capNegative portCap)))
        ⟨-portCap.normal.anchor,gapCap-portCap.normal.anchor⟩).hi ≤ portAllowanceCost := by
  native_decide

theorem normal_gate : normal.price+normalAllowancePrice = 0 ∧
    normal.intercept+normalAllowanceCost ≤ 31081/100000 := by
  norm_num [normal,normalAllowancePrice,normalAllowanceCost]

theorem port_gate : (portNormal.price+portWide.price)/4+portAllowancePrice = 0 ∧
    (portNormal.intercept+portWide.intercept)/4+portAllowanceCost ≤ 187/625 := by
  norm_num [portNormal,portWide,portAllowancePrice,portAllowanceCost]

theorem budgets :
    4*(2063/10000 : ℚ)+2*(73/400)+31081/100000-1+6*gapCap < 1 ∧
    5*(2063/10000 : ℚ)+73/400+187/625-1+6*gapCap < 1 := by
  norm_num [gapCap]

end DiskCovering.N23.Lower.Geometry.SharedShadowCapCheck
