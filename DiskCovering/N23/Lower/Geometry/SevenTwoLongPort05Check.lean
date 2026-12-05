module

public import DiskCovering.N23.Lower.Geometry.SevenTwoLongPort05Data
meta import DiskCovering.N23.Lower.Geometry.SevenTwoLongPort05Data

@[expose] public section

/-! Generated from the twelve prescribed seven-root radial bands. -/
namespace DiskCovering.N23.Geometry.SevenTwoLongPort05Check
open SupportCapacity DiskCovering.Interval

theorem checked : PortSecantCertificate.check SevenTwoLongPort05Data.value = true := by
  native_decide

end DiskCovering.N23.Geometry.SevenTwoLongPort05Check
