module

public import DiskCovering.N23.Lower.Geometry.SevenTwoLongPort01Data
meta import DiskCovering.N23.Lower.Geometry.SevenTwoLongPort01Data

@[expose] public section

/-! Generated from the twelve prescribed seven-root radial bands. -/
namespace DiskCovering.N23.Lower.Geometry.SevenTwoLongPort01Check
open Energy.SupportCapacity Exact.Interval

theorem checked : DiskCovering.N23.Lower.Geometry.PortSecantCertificate.check DiskCovering.N23.Lower.Geometry.SevenTwoLongPort01Data.value = true := by
  native_decide

end DiskCovering.N23.Lower.Geometry.SevenTwoLongPort01Check
