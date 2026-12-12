module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Data.ResidualPart00
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Data.ResidualPart00
public import DiskCovering.N27.Lower.B17.Posterior.Product.Bundle02
meta import DiskCovering.N27.Lower.B17.Posterior.Product.Bundle02
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Data.ResidualPart01
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Data.ResidualPart01

@[expose] public section

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine
private theorem residualpart00Checked : ((((residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual000.part000Exits Data.Residual000.part000Keys Data.Residual000.part000Code && residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual000.part001Exits Data.Residual000.part001Keys Data.Residual000.part001Code) && (residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual000.part002Exits Data.Residual000.part002Keys Data.Residual000.part002Code && (residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual000.part003Exits Data.Residual000.part003Keys Data.Residual000.part003Code && residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual000.part004Exits Data.Residual000.part004Keys Data.Residual000.part004Code))) && ((residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual001.part005Exits Data.Residual001.part005Keys Data.Residual001.part005Code && (residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual001.part006Exits Data.Residual001.part006Keys Data.Residual001.part006Code && residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual001.part007Exits Data.Residual001.part007Keys Data.Residual001.part007Code)) && (residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual001.part008Exits Data.Residual001.part008Keys Data.Residual001.part008Code && (residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual001.part009Exits Data.Residual001.part009Keys Data.Residual001.part009Code && residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual001.part010Exits Data.Residual001.part010Keys Data.Residual001.part010Code)))) && (((residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual002.part011Exits Data.Residual002.part011Keys Data.Residual002.part011Code && (residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual002.part012Exits Data.Residual002.part012Keys Data.Residual002.part012Code && residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual002.part013Exits Data.Residual002.part013Keys Data.Residual002.part013Code)) && (residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual002.part014Exits Data.Residual002.part014Keys Data.Residual002.part014Code && (residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual002.part015Exits Data.Residual002.part015Keys Data.Residual002.part015Code && residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual002.part016Exits Data.Residual002.part016Keys Data.Residual002.part016Code))) && ((residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual003.part017Exits Data.Residual003.part017Keys Data.Residual003.part017Code && (residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual003.part018Exits Data.Residual003.part018Keys Data.Residual003.part018Code && residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual003.part019Exits Data.Residual003.part019Keys Data.Residual003.part019Code)) && (residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual003.part020Exits Data.Residual003.part020Keys Data.Residual003.part020Code && (residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual003.part021Exits Data.Residual003.part021Keys Data.Residual003.part021Code && residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine Data.Residual003.part022Exits Data.Residual003.part022Keys Data.Residual003.part022Code))))) = true := by
  native_decide
end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Residual000
open Data.Residual000 (part000Code part000Exits part000Keys part001Code part001Exits part001Keys part002Code part002Exits part002Keys part003Code part003Exits part003Keys part004Code part004Exits part004Keys)
open Residual.Posterior.Product (Block join)
theorem part000Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part000Exits part000Keys part000Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart00Checked).1).1).1).1
def part000 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part000Exits part000Keys part000Code part000Gate
theorem part001Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part001Exits part001Keys part001Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart00Checked).1).1).1).2
def part001 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part001Exits part001Keys part001Code part001Gate
theorem part002Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part002Exits part002Keys part002Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart00Checked).1).1).2).1
def part002 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part002Exits part002Keys part002Code part002Gate
theorem part003Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part003Exits part003Keys part003Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart00Checked).1).1).2).2).1
def part003 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part003Exits part003Keys part003Code part003Gate
theorem part004Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part004Exits part004Keys part004Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart00Checked).1).1).2).2).2
def part004 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part004Exits part004Keys part004Code part004Gate
def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part000, part001, part002, part003, part004]
end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Residual000
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Residual001
open Data.Residual001 (part005Code part005Exits part005Keys part006Code part006Exits part006Keys part007Code part007Exits part007Keys part008Code part008Exits part008Keys part009Code part009Exits part009Keys part010Code part010Exits part010Keys)
open Residual.Posterior.Product (Block join)
theorem part005Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part005Exits part005Keys part005Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart00Checked).1).2).1).1
def part005 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part005Exits part005Keys part005Code part005Gate
theorem part006Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part006Exits part006Keys part006Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart00Checked).1).2).1).2).1
def part006 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part006Exits part006Keys part006Code part006Gate
theorem part007Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part007Exits part007Keys part007Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart00Checked).1).2).1).2).2
def part007 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part007Exits part007Keys part007Code part007Gate
theorem part008Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part008Exits part008Keys part008Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart00Checked).1).2).2).1
def part008 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part008Exits part008Keys part008Code part008Gate
theorem part009Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part009Exits part009Keys part009Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart00Checked).1).2).2).2).1
def part009 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part009Exits part009Keys part009Code part009Gate
theorem part010Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part010Exits part010Keys part010Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart00Checked).1).2).2).2).2
def part010 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part010Exits part010Keys part010Code part010Gate
def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part005, part006, part007, part008, part009, part010]
end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Residual001
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Residual002
open Data.Residual002 (part011Code part011Exits part011Keys part012Code part012Exits part012Keys part013Code part013Exits part013Keys part014Code part014Exits part014Keys part015Code part015Exits part015Keys part016Code part016Exits part016Keys)
open Residual.Posterior.Product (Block join)
theorem part011Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part011Exits part011Keys part011Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart00Checked).2).1).1).1
def part011 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part011Exits part011Keys part011Code part011Gate
theorem part012Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part012Exits part012Keys part012Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart00Checked).2).1).1).2).1
def part012 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part012Exits part012Keys part012Code part012Gate
theorem part013Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part013Exits part013Keys part013Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart00Checked).2).1).1).2).2
def part013 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part013Exits part013Keys part013Code part013Gate
theorem part014Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part014Exits part014Keys part014Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart00Checked).2).1).2).1
def part014 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part014Exits part014Keys part014Code part014Gate
theorem part015Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part015Exits part015Keys part015Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart00Checked).2).1).2).2).1
def part015 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part015Exits part015Keys part015Code part015Gate
theorem part016Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part016Exits part016Keys part016Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart00Checked).2).1).2).2).2
def part016 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part016Exits part016Keys part016Code part016Gate
def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part011, part012, part013, part014, part015, part016]
end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Residual002
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Residual003
open Data.Residual003 (part017Code part017Exits part017Keys part018Code part018Exits part018Keys part019Code part019Exits part019Keys part020Code part020Exits part020Keys part021Code part021Exits part021Keys part022Code part022Exits part022Keys)
open Residual.Posterior.Product (Block join)
theorem part017Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part017Exits part017Keys part017Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart00Checked).2).2).1).1
def part017 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part017Exits part017Keys part017Code part017Gate
theorem part018Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part018Exits part018Keys part018Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart00Checked).2).2).1).2).1
def part018 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part018Exits part018Keys part018Code part018Gate
theorem part019Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part019Exits part019Keys part019Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart00Checked).2).2).1).2).2
def part019 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part019Exits part019Keys part019Code part019Gate
theorem part020Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part020Exits part020Keys part020Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart00Checked).2).2).2).1
def part020 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part020Exits part020Keys part020Code part020Gate
theorem part021Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part021Exits part021Keys part021Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart00Checked).2).2).2).2).1
def part021 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part021Exits part021Keys part021Code part021Gate
theorem part022Gate :
    residualGate PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine part022Exits part022Keys part022Code = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.residualpart00Checked).2).2).2).2).2
def part022 : Block 16 PhaseClosure.B17ProductFinite.contextNine :=
  residual PhaseClosure.B17ProductFinite.contextNine PhaseClosure.B17ProductFinite.coreNine PhaseClosure.B17ProductFinite.context_nine_core part022Exits part022Keys part022Code part022Gate
def certified : Block 16 PhaseClosure.B17ProductFinite.contextNine := join [part017, part018, part019, part020, part021, part022]
end DiskCovering.N27.Lower.B17.Posterior.Product.B17Nine.Residual003
end
