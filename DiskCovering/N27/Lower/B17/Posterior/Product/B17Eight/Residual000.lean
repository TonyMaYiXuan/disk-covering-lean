module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Residual000.Data
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Residual000.Data
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Exits
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Exits

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Eight.Residual000

theorem part000Gate :
    residualGate DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight part000Exits part000Keys part000Code = true := by native_decide
def part000 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  residual DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part000Exits part000Keys part000Code part000Gate

theorem part001Gate :
    residualGate DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight part001Exits part001Keys part001Code = true := by native_decide
def part001 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  residual DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part001Exits part001Keys part001Code part001Gate

def certified : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight := join [part000, part001]

end DiskCovering.N27.Posterior.Product.B17Eight.Residual000
