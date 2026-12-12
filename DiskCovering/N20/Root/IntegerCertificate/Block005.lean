module

public import DiskCovering.Exact.Certificate.FiniteRangeCheck
public import DiskCovering.N20.Root.IntegerBlockRuntime
meta import DiskCovering.Exact.Certificate.FiniteRangeCheck
meta import DiskCovering.N20.Root.IntegerBlockRuntime

@[expose] public section

namespace DiskCovering.N20.Root.IntegerCertificate.Block005

open IntegerRuntime

theorem checked : Exact.Certificate.FiniteRangeCheck.check checkAt 125 25 = true := by
  native_decide

end DiskCovering.N20.Root.IntegerCertificate.Block005
