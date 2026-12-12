module

public import DiskCovering.N30.Lower.B18.K10.Bare.Ports.TwoTable
meta import DiskCovering.N30.Lower.B18.K10.Bare.Ports.TwoTable

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.Ports.TwoChecks.Part09
open DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBareTwoPorts

theorem checked : explorePruned 5 8 (paid 8 5) 10 18 [] = true := by
  native_decide

end DiskCovering.N30.Lower.B18.K10.Bare.Ports.TwoChecks.Part09
