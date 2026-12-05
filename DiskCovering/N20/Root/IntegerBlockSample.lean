module

public import DiskCovering.N20.Root.IntegerBlockRuntime

meta import DiskCovering.Basic
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Exact.Certificate.FastFin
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

/-! A few actual rows at both ends exercise the reusable block interface. -/
namespace DiskCovering.N20.Root.IntegerRuntime

def blockSample : Bool := ([0, 1, 2, 196, 197] : List (Fin 198)).all checkAt

theorem block_sample_checked : blockSample = true := by native_decide

end DiskCovering.N20.Root.IntegerRuntime
