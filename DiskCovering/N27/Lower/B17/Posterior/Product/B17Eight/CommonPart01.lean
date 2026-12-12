module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Data.Part00
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Data.Part00
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck

@[expose] public section

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Common004
open Data.Common004 (part062Rows part063Rows part064Rows part065Rows part066Rows part067Rows part068Rows part069Rows part070Rows part071Rows part072Rows part073Rows part074Rows part075Rows part076Rows part077Rows)
open Residual.Posterior.Product (Block coreMask direct directCheck join)

private def parts : List (List (Nat × Nat)) :=
  [part062Rows, part063Rows, part064Rows, part065Rows,
    part066Rows, part067Rows, part068Rows, part069Rows,
    part070Rows, part071Rows, part072Rows, part073Rows,
    part074Rows, part075Rows, part076Rows, part077Rows]

private theorem checked : DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.check parts = true := by native_decide

theorem part062Gate :
    part062Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨0, by decide⟩
def part062 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part062Rows part062Gate

theorem part063Gate :
    part063Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨1, by decide⟩
def part063 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part063Rows part063Gate

theorem part064Gate :
    part064Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨2, by decide⟩
def part064 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part064Rows part064Gate

theorem part065Gate :
    part065Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨3, by decide⟩
def part065 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part065Rows part065Gate

theorem part066Gate :
    part066Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨4, by decide⟩
def part066 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part066Rows part066Gate

theorem part067Gate :
    part067Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨5, by decide⟩
def part067 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part067Rows part067Gate

theorem part068Gate :
    part068Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨6, by decide⟩
def part068 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part068Rows part068Gate

theorem part069Gate :
    part069Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨7, by decide⟩
def part069 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part069Rows part069Gate

theorem part070Gate :
    part070Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨8, by decide⟩
def part070 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part070Rows part070Gate

theorem part071Gate :
    part071Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨9, by decide⟩
def part071 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part071Rows part071Gate

theorem part072Gate :
    part072Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨10, by decide⟩
def part072 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part072Rows part072Gate

theorem part073Gate :
    part073Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨11, by decide⟩
def part073 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part073Rows part073Gate

theorem part074Gate :
    part074Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨12, by decide⟩
def part074 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part074Rows part074Gate

theorem part075Gate :
    part075Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨13, by decide⟩
def part075 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part075Rows part075Gate

theorem part076Gate :
    part076Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨14, by decide⟩
def part076 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part076Rows part076Gate

theorem part077Gate :
    part077Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨15, by decide⟩
def part077 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part077Rows part077Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextEight := join [part062, part063, part064, part065, part066, part067, part068, part069, part070, part071, part072, part073, part074, part075, part076, part077]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Common004
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Common005
open Data.Common005 (part078Rows part079Rows part080Rows part081Rows part082Rows part083Rows part084Rows part085Rows part086Rows part087Rows part088Rows part089Rows part090Rows part091Rows part092Rows part093Rows)
open Residual.Posterior.Product (Block coreMask direct directCheck join)

private def parts : List (List (Nat × Nat)) :=
  [part078Rows, part079Rows, part080Rows, part081Rows,
    part082Rows, part083Rows, part084Rows, part085Rows,
    part086Rows, part087Rows, part088Rows, part089Rows,
    part090Rows, part091Rows, part092Rows, part093Rows]

private theorem checked : DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.check parts = true := by native_decide

theorem part078Gate :
    part078Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨0, by decide⟩
def part078 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part078Rows part078Gate

theorem part079Gate :
    part079Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨1, by decide⟩
def part079 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part079Rows part079Gate

theorem part080Gate :
    part080Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨2, by decide⟩
def part080 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part080Rows part080Gate

theorem part081Gate :
    part081Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨3, by decide⟩
def part081 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part081Rows part081Gate

theorem part082Gate :
    part082Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨4, by decide⟩
def part082 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part082Rows part082Gate

theorem part083Gate :
    part083Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨5, by decide⟩
def part083 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part083Rows part083Gate

theorem part084Gate :
    part084Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨6, by decide⟩
def part084 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part084Rows part084Gate

theorem part085Gate :
    part085Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨7, by decide⟩
def part085 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part085Rows part085Gate

theorem part086Gate :
    part086Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨8, by decide⟩
def part086 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part086Rows part086Gate

theorem part087Gate :
    part087Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨9, by decide⟩
def part087 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part087Rows part087Gate

theorem part088Gate :
    part088Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨10, by decide⟩
def part088 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part088Rows part088Gate

theorem part089Gate :
    part089Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨11, by decide⟩
def part089 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part089Rows part089Gate

theorem part090Gate :
    part090Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨12, by decide⟩
def part090 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part090Rows part090Gate

theorem part091Gate :
    part091Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨13, by decide⟩
def part091 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part091Rows part091Gate

theorem part092Gate :
    part092Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨14, by decide⟩
def part092 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part092Rows part092Gate

theorem part093Gate :
    part093Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨15, by decide⟩
def part093 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part093Rows part093Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextEight := join [part078, part079, part080, part081, part082, part083, part084, part085, part086, part087, part088, part089, part090, part091, part092, part093]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Common005
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Common006
open Data.Common006 (part094Rows part095Rows part096Rows part097Rows part098Rows part099Rows part100Rows part101Rows part102Rows part103Rows part104Rows part105Rows part106Rows part107Rows part108Rows part109Rows)
open Residual.Posterior.Product (Block coreMask direct directCheck join)

private def parts : List (List (Nat × Nat)) :=
  [part094Rows, part095Rows, part096Rows, part097Rows,
    part098Rows, part099Rows, part100Rows, part101Rows,
    part102Rows, part103Rows, part104Rows, part105Rows,
    part106Rows, part107Rows, part108Rows, part109Rows]

private theorem checked : DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.check parts = true := by native_decide

theorem part094Gate :
    part094Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨0, by decide⟩
def part094 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part094Rows part094Gate

theorem part095Gate :
    part095Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨1, by decide⟩
def part095 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part095Rows part095Gate

theorem part096Gate :
    part096Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨2, by decide⟩
def part096 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part096Rows part096Gate

theorem part097Gate :
    part097Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨3, by decide⟩
def part097 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part097Rows part097Gate

theorem part098Gate :
    part098Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨4, by decide⟩
def part098 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part098Rows part098Gate

theorem part099Gate :
    part099Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨5, by decide⟩
def part099 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part099Rows part099Gate

theorem part100Gate :
    part100Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨6, by decide⟩
def part100 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part100Rows part100Gate

theorem part101Gate :
    part101Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨7, by decide⟩
def part101 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part101Rows part101Gate

theorem part102Gate :
    part102Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨8, by decide⟩
def part102 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part102Rows part102Gate

theorem part103Gate :
    part103Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨9, by decide⟩
def part103 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part103Rows part103Gate

theorem part104Gate :
    part104Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨10, by decide⟩
def part104 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part104Rows part104Gate

theorem part105Gate :
    part105Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨11, by decide⟩
def part105 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part105Rows part105Gate

theorem part106Gate :
    part106Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨12, by decide⟩
def part106 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part106Rows part106Gate

theorem part107Gate :
    part107Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨13, by decide⟩
def part107 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part107Rows part107Gate

theorem part108Gate :
    part108Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨14, by decide⟩
def part108 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part108Rows part108Gate

theorem part109Gate :
    part109Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨15, by decide⟩
def part109 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part109Rows part109Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextEight := join [part094, part095, part096, part097, part098, part099, part100, part101, part102, part103, part104, part105, part106, part107, part108, part109]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Common006
end
