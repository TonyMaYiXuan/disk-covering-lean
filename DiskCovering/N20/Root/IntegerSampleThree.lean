module

public import DiskCovering.N20.Root.IntegerRuntime

meta import DiskCovering.Basic
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Matrix.SparseAccum
meta import DiskCovering.N20.Root.Data
meta import DiskCovering.N20.Root.Input
meta import DiskCovering.N20.Root.IntegerArithmetic
meta import DiskCovering.N20.Root.IntegerRuntime
meta import DiskCovering.N20.Root.IntegralCoefficients
meta import DiskCovering.N20.Root.Inverse.Block000
meta import DiskCovering.N20.Root.Inverse.Block001
meta import DiskCovering.N20.Root.Inverse.Block002
meta import DiskCovering.N20.Root.Inverse.Block003
meta import DiskCovering.N20.Root.PolynomialData
meta import DiskCovering.N20.Root.QuadraticInput

@[expose] public section

/-! Three actual rows share one preparation. This is a performance and finite
arithmetic sample, not equivalence to the rational checker. -/
namespace DiskCovering.N20.Root.IntegerRuntime

def sampleThree : Bool :=
  let prepared := prepare
  prepared.rowBounds 0 && prepared.rowBounds 99 && prepared.rowBounds 197

theorem sample_three_checked : sampleThree = true := by native_decide

end DiskCovering.N20.Root.IntegerRuntime
