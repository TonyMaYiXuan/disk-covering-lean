module

public import DiskCovering.N13.Root.Checker
meta import DiskCovering.N13.Root.Checker
meta import DiskCovering.N13.Root.Input
meta import DiskCovering.N13.Root.Polynomial
meta import DiskCovering.N13.Root.InverseBlock000
meta import DiskCovering.N13.Root.InverseBlock001
meta import DiskCovering.N13.Root.InverseBlock002
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Exact.Certificate.FinsetCheck

@[expose] public section

namespace DiskCovering.N13.Root

theorem accepted : check certificate = true := by native_decide

end DiskCovering.N13.Root
