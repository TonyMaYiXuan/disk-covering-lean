module

public import DiskCovering.N30.Lower.B18.K10.Bare.Ports.TwoTable
meta import DiskCovering.N30.Lower.B18.K10.Bare.Ports.TwoTable

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.Ports.TwoChecks.Part00
open DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBareTwoPorts

theorem checked (s : Fin 10) : explorePruned 4 s (paid s 4) 10 18 [] = true := by
  revert s; native_decide

end DiskCovering.N30.Lower.B18.K10.Bare.Ports.TwoChecks.Part00
