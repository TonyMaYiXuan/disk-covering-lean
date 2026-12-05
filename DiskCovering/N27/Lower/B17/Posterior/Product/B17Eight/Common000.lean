module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Common000.Data
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Common000.Data
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Eight.Common000

private def parts : List (List (Nat × Nat)) :=
  [part000Rows, part001Rows, part002Rows, part003Rows,
    part004Rows, part005Rows, part006Rows, part007Rows,
    part008Rows, part009Rows, part010Rows, part011Rows,
    part012Rows, part013Rows, part014Rows]

private theorem checked : CommonCheck.check parts = true := by native_decide

theorem part000Gate :
    part000Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨0, by decide⟩
def part000 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part000Rows part000Gate

theorem part001Gate :
    part001Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨1, by decide⟩
def part001 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part001Rows part001Gate

theorem part002Gate :
    part002Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨2, by decide⟩
def part002 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part002Rows part002Gate

theorem part003Gate :
    part003Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨3, by decide⟩
def part003 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part003Rows part003Gate

theorem part004Gate :
    part004Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨4, by decide⟩
def part004 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part004Rows part004Gate

theorem part005Gate :
    part005Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨5, by decide⟩
def part005 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part005Rows part005Gate

theorem part006Gate :
    part006Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨6, by decide⟩
def part006 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part006Rows part006Gate

theorem part007Gate :
    part007Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨7, by decide⟩
def part007 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part007Rows part007Gate

theorem part008Gate :
    part008Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨8, by decide⟩
def part008 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part008Rows part008Gate

theorem part009Gate :
    part009Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨9, by decide⟩
def part009 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part009Rows part009Gate

theorem part010Gate :
    part010Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨10, by decide⟩
def part010 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part010Rows part010Gate

theorem part011Gate :
    part011Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨11, by decide⟩
def part011 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part011Rows part011Gate

theorem part012Gate :
    part012Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨12, by decide⟩
def part012 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part012Rows part012Gate

theorem part013Gate :
    part013Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨13, by decide⟩
def part013 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part013Rows part013Gate

theorem part014Gate :
    part014Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨14, by decide⟩
def part014 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part014Rows part014Gate

def certified : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight := join [part000, part001, part002, part003, part004, part005, part006, part007, part008, part009, part010, part011, part012, part013, part014]

end DiskCovering.N27.Posterior.Product.B17Eight.Common000
