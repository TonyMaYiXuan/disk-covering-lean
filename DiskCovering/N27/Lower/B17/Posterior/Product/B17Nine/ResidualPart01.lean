module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Data.ResidualPart01
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Data.ResidualPart01
public import DiskCovering.N27.Lower.B17.Posterior.Product.Bundle02
meta import DiskCovering.N27.Lower.B17.Posterior.Product.Bundle02

@[expose] public section

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine
private theorem residualpart01Checked : ((((residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual004.part023Exits Data.Residual004.part023Keys Data.Residual004.part023Code && (residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual004.part024Exits Data.Residual004.part024Keys Data.Residual004.part024Code && residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual004.part025Exits Data.Residual004.part025Keys Data.Residual004.part025Code)) && (residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual004.part026Exits Data.Residual004.part026Keys Data.Residual004.part026Code && (residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual004.part027Exits Data.Residual004.part027Keys Data.Residual004.part027Code && residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual004.part028Exits Data.Residual004.part028Keys Data.Residual004.part028Code))) && ((residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual005.part029Exits Data.Residual005.part029Keys Data.Residual005.part029Code && (residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual005.part030Exits Data.Residual005.part030Keys Data.Residual005.part030Code && residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual005.part031Exits Data.Residual005.part031Keys Data.Residual005.part031Code)) && (residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual005.part032Exits Data.Residual005.part032Keys Data.Residual005.part032Code && (residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual005.part033Exits Data.Residual005.part033Keys Data.Residual005.part033Code && residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual005.part034Exits Data.Residual005.part034Keys Data.Residual005.part034Code)))) && (((residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual006.part035Exits Data.Residual006.part035Keys Data.Residual006.part035Code && (residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual006.part036Exits Data.Residual006.part036Keys Data.Residual006.part036Code && residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual006.part037Exits Data.Residual006.part037Keys Data.Residual006.part037Code)) && (residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual006.part038Exits Data.Residual006.part038Keys Data.Residual006.part038Code && (residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual006.part039Exits Data.Residual006.part039Keys Data.Residual006.part039Code && residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual006.part040Exits Data.Residual006.part040Keys Data.Residual006.part040Code))) && ((residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual007.part041Exits Data.Residual007.part041Keys Data.Residual007.part041Code && (residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual007.part042Exits Data.Residual007.part042Keys Data.Residual007.part042Code && residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual007.part043Exits Data.Residual007.part043Keys Data.Residual007.part043Code)) && (residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual007.part044Exits Data.Residual007.part044Keys Data.Residual007.part044Code && (residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual007.part045Exits Data.Residual007.part045Keys Data.Residual007.part045Code && residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual007.part046Exits Data.Residual007.part046Keys Data.Residual007.part046Code))))) = true := by
  native_decide
end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Residual004
open Data.Residual004 (part023Code part023Exits part023Keys part024Code part024Exits part024Keys part025Code part025Exits part025Keys part026Code part026Exits part026Keys part027Code part027Exits part027Keys part028Code part028Exits part028Keys)
open Residual.Posterior.Product (Block join)
theorem part023Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part023Exits part023Keys part023Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart01Checked).1).1).1).1
def part023 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part023Exits part023Keys part023Code part023Gate
theorem part024Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part024Exits part024Keys part024Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart01Checked).1).1).1).2).1
def part024 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part024Exits part024Keys part024Code part024Gate
theorem part025Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part025Exits part025Keys part025Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart01Checked).1).1).1).2).2
def part025 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part025Exits part025Keys part025Code part025Gate
theorem part026Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part026Exits part026Keys part026Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart01Checked).1).1).2).1
def part026 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part026Exits part026Keys part026Code part026Gate
theorem part027Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part027Exits part027Keys part027Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart01Checked).1).1).2).2).1
def part027 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part027Exits part027Keys part027Code part027Gate
theorem part028Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part028Exits part028Keys part028Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart01Checked).1).1).2).2).2
def part028 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part028Exits part028Keys part028Code part028Gate
def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part023, part024, part025, part026, part027, part028]
end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Residual004
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Residual005
open Data.Residual005 (part029Code part029Exits part029Keys part030Code part030Exits part030Keys part031Code part031Exits part031Keys part032Code part032Exits part032Keys part033Code part033Exits part033Keys part034Code part034Exits part034Keys)
open Residual.Posterior.Product (Block join)
theorem part029Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part029Exits part029Keys part029Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart01Checked).1).2).1).1
def part029 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part029Exits part029Keys part029Code part029Gate
theorem part030Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part030Exits part030Keys part030Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart01Checked).1).2).1).2).1
def part030 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part030Exits part030Keys part030Code part030Gate
theorem part031Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part031Exits part031Keys part031Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart01Checked).1).2).1).2).2
def part031 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part031Exits part031Keys part031Code part031Gate
theorem part032Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part032Exits part032Keys part032Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart01Checked).1).2).2).1
def part032 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part032Exits part032Keys part032Code part032Gate
theorem part033Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part033Exits part033Keys part033Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart01Checked).1).2).2).2).1
def part033 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part033Exits part033Keys part033Code part033Gate
theorem part034Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part034Exits part034Keys part034Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart01Checked).1).2).2).2).2
def part034 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part034Exits part034Keys part034Code part034Gate
def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part029, part030, part031, part032, part033, part034]
end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Residual005
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Residual006
open Data.Residual006 (part035Code part035Exits part035Keys part036Code part036Exits part036Keys part037Code part037Exits part037Keys part038Code part038Exits part038Keys part039Code part039Exits part039Keys part040Code part040Exits part040Keys)
open Residual.Posterior.Product (Block join)
theorem part035Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part035Exits part035Keys part035Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart01Checked).2).1).1).1
def part035 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part035Exits part035Keys part035Code part035Gate
theorem part036Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part036Exits part036Keys part036Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart01Checked).2).1).1).2).1
def part036 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part036Exits part036Keys part036Code part036Gate
theorem part037Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part037Exits part037Keys part037Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart01Checked).2).1).1).2).2
def part037 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part037Exits part037Keys part037Code part037Gate
theorem part038Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part038Exits part038Keys part038Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart01Checked).2).1).2).1
def part038 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part038Exits part038Keys part038Code part038Gate
theorem part039Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part039Exits part039Keys part039Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart01Checked).2).1).2).2).1
def part039 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part039Exits part039Keys part039Code part039Gate
theorem part040Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part040Exits part040Keys part040Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart01Checked).2).1).2).2).2
def part040 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part040Exits part040Keys part040Code part040Gate
def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part035, part036, part037, part038, part039, part040]
end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Residual006
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Residual007
open Data.Residual007 (part041Code part041Exits part041Keys part042Code part042Exits part042Keys part043Code part043Exits part043Keys part044Code part044Exits part044Keys part045Code part045Exits part045Keys part046Code part046Exits part046Keys)
open Residual.Posterior.Product (Block join)
theorem part041Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part041Exits part041Keys part041Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart01Checked).2).2).1).1
def part041 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part041Exits part041Keys part041Code part041Gate
theorem part042Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part042Exits part042Keys part042Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart01Checked).2).2).1).2).1
def part042 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part042Exits part042Keys part042Code part042Gate
theorem part043Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part043Exits part043Keys part043Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart01Checked).2).2).1).2).2
def part043 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part043Exits part043Keys part043Code part043Gate
theorem part044Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part044Exits part044Keys part044Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart01Checked).2).2).2).1
def part044 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part044Exits part044Keys part044Code part044Gate
theorem part045Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part045Exits part045Keys part045Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart01Checked).2).2).2).2).1
def part045 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part045Exits part045Keys part045Code part045Gate
theorem part046Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part046Exits part046Keys part046Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart01Checked).2).2).2).2).2
def part046 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part046Exits part046Keys part046Code part046Gate
def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part041, part042, part043, part044, part045, part046]
end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Residual007
end
