module

public import DiskCovering.N23.Lower.Geometry.SevenTwoLongPort04Data
meta import DiskCovering.N23.Lower.Geometry.SevenTwoLongPort04Data

@[expose] public section

/-! Generated from the twelve prescribed seven-root radial bands. -/
namespace DiskCovering.N23.Lower.Geometry.SevenTwoLongPort04Check
open Energy.SupportCapacity Exact.Interval

theorem checked : DiskCovering.N23.Lower.Geometry.PortSecantCertificate.check DiskCovering.N23.Lower.Geometry.SevenTwoLongPort04Data.value = true := by
  native_decide

end DiskCovering.N23.Lower.Geometry.SevenTwoLongPort04Check
