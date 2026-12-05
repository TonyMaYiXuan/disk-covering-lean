module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Residual000.Data
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Residual000.Data
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Exits
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Exits

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Nine.Residual000

theorem part000Gate :
    residualGate DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine DiskCovering.N27.PhaseClosure.B17ProductFinite.coreNine part000Exits part000Keys part000Code = true := by native_decide
def part000 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine :=
  residual DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine DiskCovering.N27.PhaseClosure.B17ProductFinite.coreNine DiskCovering.N27.PhaseClosure.B17ProductFinite.context_nine_core part000Exits part000Keys part000Code part000Gate

theorem part001Gate :
    residualGate DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine DiskCovering.N27.PhaseClosure.B17ProductFinite.coreNine part001Exits part001Keys part001Code = true := by native_decide
def part001 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine :=
  residual DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine DiskCovering.N27.PhaseClosure.B17ProductFinite.coreNine DiskCovering.N27.PhaseClosure.B17ProductFinite.context_nine_core part001Exits part001Keys part001Code part001Gate

theorem part002Gate :
    residualGate DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine DiskCovering.N27.PhaseClosure.B17ProductFinite.coreNine part002Exits part002Keys part002Code = true := by native_decide
def part002 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine :=
  residual DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine DiskCovering.N27.PhaseClosure.B17ProductFinite.coreNine DiskCovering.N27.PhaseClosure.B17ProductFinite.context_nine_core part002Exits part002Keys part002Code part002Gate

theorem part003Gate :
    residualGate DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine DiskCovering.N27.PhaseClosure.B17ProductFinite.coreNine part003Exits part003Keys part003Code = true := by native_decide
def part003 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine :=
  residual DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine DiskCovering.N27.PhaseClosure.B17ProductFinite.coreNine DiskCovering.N27.PhaseClosure.B17ProductFinite.context_nine_core part003Exits part003Keys part003Code part003Gate

theorem part004Gate :
    residualGate DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine DiskCovering.N27.PhaseClosure.B17ProductFinite.coreNine part004Exits part004Keys part004Code = true := by native_decide
def part004 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine :=
  residual DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine DiskCovering.N27.PhaseClosure.B17ProductFinite.coreNine DiskCovering.N27.PhaseClosure.B17ProductFinite.context_nine_core part004Exits part004Keys part004Code part004Gate

def certified : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine := join [part000, part001, part002, part003, part004]

end DiskCovering.N27.Posterior.Product.B17Nine.Residual000
