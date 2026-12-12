module

public import DiskCovering.N23.Lower.Geometry.SevenTwoLongCommonData
public import DiskCovering.N23.Lower.Geometry.SevenTwoLongPort00Check
meta import DiskCovering.N23.Lower.Geometry.SevenTwoLongCommonData
meta import DiskCovering.N23.Lower.Geometry.SevenTwoLongPort00Check

@[expose] public section

/-! Generated from the twelve prescribed seven-root radial bands. -/
namespace DiskCovering.N23.Lower.Geometry.SevenTwoLongCommonCheck
open Root (gapCap)
open Energy.SupportCapacity Exact.Interval

open DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate DiskCovering.N23.Lower.Geometry.SevenTwoLongCommonData

theorem normal_checked : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check normal = true := by native_decide
theorem port_checked : DiskCovering.N23.Lower.Geometry.PortSecantCertificate.check port = true := DiskCovering.N23.Lower.Geometry.SevenTwoLongPort00Check.checked

theorem normal_shape : normal.kind = .E ∧ normal.eta = eta ∧ normal.price = outerPrice+arcPrice := by
  decide +kernel

theorem port_shape : port.coefficient = 1 ∧ port.narrow = 1 ∧ port.constant = 0 ∧
    port.sineTerm = 0 ∧ port.eta = eta ∧ port.price = outerPrice+arcPrice := by
  decide +kernel

theorem budget (k : Kind) : 2*eta+outerPrice*(2*gapCap-1)+arcPrice*(6*gapCap-1)+
    ((4-k.normalCount : ℕ) : ℚ)*normal.intercept+(k.normalCount : ℚ)*port.bound+
      limitN+limit k < 1 := by
  cases k <;> norm_num [eta,outerPrice,arcPrice,normal,port,DiskCovering.N23.Lower.Geometry.SevenTwoLongPort00Data.value,
    SevenTwoLongCertificate.Kind.normalCount,limit,limitN,limitM,limitT,gapCap]

end DiskCovering.N23.Lower.Geometry.SevenTwoLongCommonCheck
