module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Data.Part00
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Data.Part00
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck

@[expose] public section

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Common000
open Data.Common000 (part000Rows part001Rows part002Rows part003Rows part004Rows part005Rows part006Rows part007Rows part008Rows part009Rows part010Rows part011Rows part012Rows part013Rows part014Rows)
open Residual.Posterior.Product (Block coreMask direct directCheck join)

private def parts : List (List (Nat × Nat)) :=
  [part000Rows, part001Rows, part002Rows, part003Rows,
    part004Rows, part005Rows, part006Rows, part007Rows,
    part008Rows, part009Rows, part010Rows, part011Rows,
    part012Rows, part013Rows, part014Rows]

private theorem checked : DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.check parts = true := by native_decide

theorem part000Gate :
    part000Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨0, by decide⟩
def part000 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part000Rows part000Gate

theorem part001Gate :
    part001Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨1, by decide⟩
def part001 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part001Rows part001Gate

theorem part002Gate :
    part002Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨2, by decide⟩
def part002 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part002Rows part002Gate

theorem part003Gate :
    part003Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨3, by decide⟩
def part003 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part003Rows part003Gate

theorem part004Gate :
    part004Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨4, by decide⟩
def part004 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part004Rows part004Gate

theorem part005Gate :
    part005Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨5, by decide⟩
def part005 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part005Rows part005Gate

theorem part006Gate :
    part006Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨6, by decide⟩
def part006 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part006Rows part006Gate

theorem part007Gate :
    part007Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨7, by decide⟩
def part007 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part007Rows part007Gate

theorem part008Gate :
    part008Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨8, by decide⟩
def part008 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part008Rows part008Gate

theorem part009Gate :
    part009Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨9, by decide⟩
def part009 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part009Rows part009Gate

theorem part010Gate :
    part010Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨10, by decide⟩
def part010 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part010Rows part010Gate

theorem part011Gate :
    part011Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨11, by decide⟩
def part011 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part011Rows part011Gate

theorem part012Gate :
    part012Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨12, by decide⟩
def part012 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part012Rows part012Gate

theorem part013Gate :
    part013Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨13, by decide⟩
def part013 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part013Rows part013Gate

theorem part014Gate :
    part014Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨14, by decide⟩
def part014 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part014Rows part014Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextEight := join [part000, part001, part002, part003, part004, part005, part006, part007, part008, part009, part010, part011, part012, part013, part014]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Common000
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Common001
open Data.Common001 (part015Rows part016Rows part017Rows part018Rows part019Rows part020Rows part021Rows part022Rows part023Rows part024Rows part025Rows part026Rows part027Rows part028Rows part029Rows part030Rows)
open Residual.Posterior.Product (Block coreMask direct directCheck join)

private def parts : List (List (Nat × Nat)) :=
  [part015Rows, part016Rows, part017Rows, part018Rows,
    part019Rows, part020Rows, part021Rows, part022Rows,
    part023Rows, part024Rows, part025Rows, part026Rows,
    part027Rows, part028Rows, part029Rows, part030Rows]

private theorem checked : DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.check parts = true := by native_decide

theorem part015Gate :
    part015Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨0, by decide⟩
def part015 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part015Rows part015Gate

theorem part016Gate :
    part016Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨1, by decide⟩
def part016 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part016Rows part016Gate

theorem part017Gate :
    part017Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨2, by decide⟩
def part017 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part017Rows part017Gate

theorem part018Gate :
    part018Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨3, by decide⟩
def part018 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part018Rows part018Gate

theorem part019Gate :
    part019Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨4, by decide⟩
def part019 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part019Rows part019Gate

theorem part020Gate :
    part020Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨5, by decide⟩
def part020 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part020Rows part020Gate

theorem part021Gate :
    part021Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨6, by decide⟩
def part021 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part021Rows part021Gate

theorem part022Gate :
    part022Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨7, by decide⟩
def part022 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part022Rows part022Gate

theorem part023Gate :
    part023Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨8, by decide⟩
def part023 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part023Rows part023Gate

theorem part024Gate :
    part024Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨9, by decide⟩
def part024 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part024Rows part024Gate

theorem part025Gate :
    part025Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨10, by decide⟩
def part025 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part025Rows part025Gate

theorem part026Gate :
    part026Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨11, by decide⟩
def part026 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part026Rows part026Gate

theorem part027Gate :
    part027Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨12, by decide⟩
def part027 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part027Rows part027Gate

theorem part028Gate :
    part028Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨13, by decide⟩
def part028 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part028Rows part028Gate

theorem part029Gate :
    part029Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨14, by decide⟩
def part029 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part029Rows part029Gate

theorem part030Gate :
    part030Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨15, by decide⟩
def part030 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part030Rows part030Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextEight := join [part015, part016, part017, part018, part019, part020, part021, part022, part023, part024, part025, part026, part027, part028, part029, part030]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Common001
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Common002
open Data.Common002 (part031Rows part032Rows part033Rows part034Rows part035Rows part036Rows part037Rows part038Rows part039Rows part040Rows part041Rows part042Rows part043Rows part044Rows part045Rows part046Rows)
open Residual.Posterior.Product (Block coreMask direct directCheck join)

private def parts : List (List (Nat × Nat)) :=
  [part031Rows, part032Rows, part033Rows, part034Rows,
    part035Rows, part036Rows, part037Rows, part038Rows,
    part039Rows, part040Rows, part041Rows, part042Rows,
    part043Rows, part044Rows, part045Rows, part046Rows]

private theorem checked : DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.check parts = true := by native_decide

theorem part031Gate :
    part031Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨0, by decide⟩
def part031 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part031Rows part031Gate

theorem part032Gate :
    part032Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨1, by decide⟩
def part032 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part032Rows part032Gate

theorem part033Gate :
    part033Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨2, by decide⟩
def part033 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part033Rows part033Gate

theorem part034Gate :
    part034Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨3, by decide⟩
def part034 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part034Rows part034Gate

theorem part035Gate :
    part035Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨4, by decide⟩
def part035 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part035Rows part035Gate

theorem part036Gate :
    part036Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨5, by decide⟩
def part036 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part036Rows part036Gate

theorem part037Gate :
    part037Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨6, by decide⟩
def part037 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part037Rows part037Gate

theorem part038Gate :
    part038Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨7, by decide⟩
def part038 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part038Rows part038Gate

theorem part039Gate :
    part039Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨8, by decide⟩
def part039 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part039Rows part039Gate

theorem part040Gate :
    part040Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨9, by decide⟩
def part040 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part040Rows part040Gate

theorem part041Gate :
    part041Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨10, by decide⟩
def part041 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part041Rows part041Gate

theorem part042Gate :
    part042Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨11, by decide⟩
def part042 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part042Rows part042Gate

theorem part043Gate :
    part043Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨12, by decide⟩
def part043 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part043Rows part043Gate

theorem part044Gate :
    part044Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨13, by decide⟩
def part044 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part044Rows part044Gate

theorem part045Gate :
    part045Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨14, by decide⟩
def part045 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part045Rows part045Gate

theorem part046Gate :
    part046Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨15, by decide⟩
def part046 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part046Rows part046Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextEight := join [part031, part032, part033, part034, part035, part036, part037, part038, part039, part040, part041, part042, part043, part044, part045, part046]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Common002
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Common003
open Data.Common003 (part047Rows part048Rows part049Rows part050Rows part051Rows part052Rows part053Rows part054Rows part055Rows part056Rows part057Rows part058Rows part059Rows part060Rows part061Rows)
open Residual.Posterior.Product (Block coreMask direct directCheck join)

private def parts : List (List (Nat × Nat)) :=
  [part047Rows, part048Rows, part049Rows, part050Rows,
    part051Rows, part052Rows, part053Rows, part054Rows,
    part055Rows, part056Rows, part057Rows, part058Rows,
    part059Rows, part060Rows, part061Rows]

private theorem checked : DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.check parts = true := by native_decide

theorem part047Gate :
    part047Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨0, by decide⟩
def part047 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part047Rows part047Gate

theorem part048Gate :
    part048Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨1, by decide⟩
def part048 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part048Rows part048Gate

theorem part049Gate :
    part049Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨2, by decide⟩
def part049 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part049Rows part049Gate

theorem part050Gate :
    part050Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨3, by decide⟩
def part050 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part050Rows part050Gate

theorem part051Gate :
    part051Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨4, by decide⟩
def part051 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part051Rows part051Gate

theorem part052Gate :
    part052Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨5, by decide⟩
def part052 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part052Rows part052Gate

theorem part053Gate :
    part053Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨6, by decide⟩
def part053 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part053Rows part053Gate

theorem part054Gate :
    part054Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨7, by decide⟩
def part054 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part054Rows part054Gate

theorem part055Gate :
    part055Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨8, by decide⟩
def part055 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part055Rows part055Gate

theorem part056Gate :
    part056Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨9, by decide⟩
def part056 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part056Rows part056Gate

theorem part057Gate :
    part057Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨10, by decide⟩
def part057 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part057Rows part057Gate

theorem part058Gate :
    part058Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨11, by decide⟩
def part058 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part058Rows part058Gate

theorem part059Gate :
    part059Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨12, by decide⟩
def part059 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part059Rows part059Gate

theorem part060Gate :
    part060Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨13, by decide⟩
def part060 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part060Rows part060Gate

theorem part061Gate :
    part061Rows.all (directCheck b17Exit PhaseClosure.B17ProductFinite.contextEight (coreMask PhaseClosure.B17ProductFinite.coreEight)) = true :=
  DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck.partGate checked ⟨14, by decide⟩
def part061 : Block 16 PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit PhaseClosure.B17ProductFinite.contextEight PhaseClosure.B17ProductFinite.coreEight PhaseClosure.B17ProductFinite.context_eight_core part061Rows part061Gate

def certified : Block 16 PhaseClosure.B17ProductFinite.contextEight := join [part047, part048, part049, part050, part051, part052, part053, part054, part055, part056, part057, part058, part059, part060, part061]

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Common003
end
