module

public import DiskCovering.Exact.Certificate.FiniteRangeCheck
public import DiskCovering.N20.Root.IntegerBlockRuntime

meta import DiskCovering.Basic
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FiniteRangeCheck
meta import DiskCovering.Exact.Matrix.SparseAccum
meta import DiskCovering.N20.Root.Data
meta import DiskCovering.N20.Root.Input
meta import DiskCovering.N20.Root.IntegerArithmetic
meta import DiskCovering.N20.Root.IntegerBlockRuntime
meta import DiskCovering.N20.Root.IntegerRuntime
meta import DiskCovering.N20.Root.IntegralCoefficients
meta import DiskCovering.N20.Root.Inverse.Block000
meta import DiskCovering.N20.Root.Inverse.Block001
meta import DiskCovering.N20.Root.Inverse.Block002
meta import DiskCovering.N20.Root.Inverse.Block003
meta import DiskCovering.N20.Root.PolynomialData
meta import DiskCovering.N20.Root.QuadraticInput

@[expose] public section

namespace DiskCovering.N20.Root.IntegerCertificate.Block004

open IntegerRuntime

theorem checked : FiniteRangeCheck.check checkAt 100 25 = true := by
  native_decide

end DiskCovering.N20.Root.IntegerCertificate.Block004
