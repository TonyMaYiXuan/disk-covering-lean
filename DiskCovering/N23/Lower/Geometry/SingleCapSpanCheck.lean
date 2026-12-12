module

public import DiskCovering.N23.Lower.Geometry.SingleCapSpanData
public import DiskCovering.Energy.SupportCapacity.SupportCapacityTangentCertificate
meta import DiskCovering.N23.Lower.Geometry.SingleCapSpanData
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityTangentCertificate

@[expose] public section

/-! Fixed rational trigonometric gates for the two original fan windows. -/
namespace DiskCovering.N23.Lower.Geometry.SingleCapSpanCheck
open Root (upperRadiusQ)
open Energy.SupportCapacity Energy.SupportCapacity.TangentCertificate DiskCovering.N23.Lower.Geometry.SingleCapSpanData

theorem fourCos_checked : Energy.SupportCapacity.TangentCertificate.checkCosPi (263 / 1000) fourCos=true := by
  native_decide

theorem omegaCos_checked : Energy.SupportCapacity.TangentCertificate.checkCosPi (21 / 50) omegaCos=true := by
  native_decide

theorem projectionLo_checked : Energy.SupportCapacity.TangentCertificate.checkSinPi (351 / 1000) projectionLo=true := by
  native_decide

theorem projectionHi_checked : Energy.SupportCapacity.TangentCertificate.checkSinPi (37 / 100) projectionHi=true := by
  native_decide

theorem projectionGamma_checked : Energy.SupportCapacity.TangentCertificate.checkSinPi (1 / 20) projectionGamma=true := by
  native_decide

theorem projectionPhaseSin_checked : Energy.SupportCapacity.TangentCertificate.checkSinPi (1913 / 5000) projectionPhaseSin=true := by
  native_decide

theorem projectionPhaseCos_checked : Energy.SupportCapacity.TangentCertificate.checkCosPi (1913 / 5000) projectionPhaseCos=true := by
  native_decide

theorem deficitLeft_checked : Energy.SupportCapacity.TangentCertificate.checkSinPi (390077143 / 2500000000) deficitLeft=true := by
  native_decide

theorem deficitRight_checked : Energy.SupportCapacity.TangentCertificate.checkSinPi (402077143 / 2500000000) deficitRight=true := by
  native_decide

theorem fixed_comparisons :
    (53/25 : ℚ)*upperRadiusQ≤fourCos.hi ∧
    (3*upperRadiusQ)^2<1+((53/25 : ℚ)*upperRadiusQ)^2-
      2*(53/25 : ℚ)*upperRadiusQ*fourCos.hi ∧
    omegaCos.hi<1/4 ∧
    0<projectionSlope ∧ 0<projectionDerivative.lo ∧
    projectionDerivative.hi≤projectionSlope*(212423/1000000 : ℚ) ∧
    projectionSlope*(29339/1000000 : ℚ)≤projectionGamma.lo ∧
    3+projectionPhaseSin.hi-projectionDerivative.lo*(1663/5000 : ℚ)-
      4*projectionLo.lo+projectionSlope*(401/1000 : ℚ)≤
        projectionSlope*(199219/500000 : ℚ) ∧
    2*upperRadiusQ*(191/100 : ℚ)≤deficitLeft.lo+deficitRight.lo := by
  decide +kernel

end DiskCovering.N23.Lower.Geometry.SingleCapSpanCheck
