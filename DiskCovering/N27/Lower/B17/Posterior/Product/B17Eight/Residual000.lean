module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Data.Part01
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Data.Part01
public import DiskCovering.N27.Lower.B17.Posterior.Product.Bundle02
meta import DiskCovering.N27.Lower.B17.Posterior.Product.Bundle02

@[expose] public section

namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Residual000
open Data.Residual000 (part000Code part000Exits part000Keys part001Code part001Exits part001Keys)
open Residual.Posterior.Product (Block join)

private def bothGates : Bool :=
  residualGate PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight part000Exits part000Keys part000Code &&
  residualGate PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight part001Exits part001Keys part001Code

private theorem checkedBoth : bothGates = true := by native_decide

theorem part000Gate :
    residualGate PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight part000Exits part000Keys part000Code = true :=
  (Bool.and_eq_true_iff.mp checkedBoth).1
def part000 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  residual PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part000Exits part000Keys part000Code part000Gate

theorem part001Gate :
    residualGate PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight part001Exits part001Keys part001Code = true :=
  (Bool.and_eq_true_iff.mp checkedBoth).2
def part001 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  residual PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part001Exits part001Keys part001Code part001Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextEight := join [part000, part001]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Residual000
