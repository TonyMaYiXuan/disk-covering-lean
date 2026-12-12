module

public import DiskCovering.N23.Lower.Geometry.SevenTwoLongPort06Data
meta import DiskCovering.N23.Lower.Geometry.SevenTwoLongPort06Data

@[expose] public section

/-! Generated from the twelve prescribed seven-root radial bands. -/
namespace DiskCovering.N23.Lower.Geometry.SevenTwoLongPort06Check
open Energy.SupportCapacity Exact.Interval

theorem checked : DiskCovering.N23.Lower.Geometry.PortSecantCertificate.check DiskCovering.N23.Lower.Geometry.SevenTwoLongPort06Data.value = true := by
  native_decide

end DiskCovering.N23.Lower.Geometry.SevenTwoLongPort06Check
