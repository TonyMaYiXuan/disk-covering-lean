module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Residual001.Data
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Residual001.Data
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Exits
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Exits

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Nine.Residual001

theorem part005Gate :
    residualGate DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine DiskCovering.N27.PhaseClosure.B17ProductFinite.coreNine part005Exits part005Keys part005Code = true := by native_decide
def part005 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine :=
  residual DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine DiskCovering.N27.PhaseClosure.B17ProductFinite.coreNine DiskCovering.N27.PhaseClosure.B17ProductFinite.context_nine_core part005Exits part005Keys part005Code part005Gate

theorem part006Gate :
    residualGate DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine DiskCovering.N27.PhaseClosure.B17ProductFinite.coreNine part006Exits part006Keys part006Code = true := by native_decide
def part006 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine :=
  residual DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine DiskCovering.N27.PhaseClosure.B17ProductFinite.coreNine DiskCovering.N27.PhaseClosure.B17ProductFinite.context_nine_core part006Exits part006Keys part006Code part006Gate

theorem part007Gate :
    residualGate DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine DiskCovering.N27.PhaseClosure.B17ProductFinite.coreNine part007Exits part007Keys part007Code = true := by native_decide
def part007 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine :=
  residual DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine DiskCovering.N27.PhaseClosure.B17ProductFinite.coreNine DiskCovering.N27.PhaseClosure.B17ProductFinite.context_nine_core part007Exits part007Keys part007Code part007Gate

theorem part008Gate :
    residualGate DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine DiskCovering.N27.PhaseClosure.B17ProductFinite.coreNine part008Exits part008Keys part008Code = true := by native_decide
def part008 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine :=
  residual DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine DiskCovering.N27.PhaseClosure.B17ProductFinite.coreNine DiskCovering.N27.PhaseClosure.B17ProductFinite.context_nine_core part008Exits part008Keys part008Code part008Gate

theorem part009Gate :
    residualGate DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine DiskCovering.N27.PhaseClosure.B17ProductFinite.coreNine part009Exits part009Keys part009Code = true := by native_decide
def part009 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine :=
  residual DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine DiskCovering.N27.PhaseClosure.B17ProductFinite.coreNine DiskCovering.N27.PhaseClosure.B17ProductFinite.context_nine_core part009Exits part009Keys part009Code part009Gate

theorem part010Gate :
    residualGate DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine DiskCovering.N27.PhaseClosure.B17ProductFinite.coreNine part010Exits part010Keys part010Code = true := by native_decide
def part010 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine :=
  residual DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine DiskCovering.N27.PhaseClosure.B17ProductFinite.coreNine DiskCovering.N27.PhaseClosure.B17ProductFinite.context_nine_core part010Exits part010Keys part010Code part010Gate

def certified : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextNine := join [part005, part006, part007, part008, part009, part010]

end DiskCovering.N27.Posterior.Product.B17Nine.Residual001
