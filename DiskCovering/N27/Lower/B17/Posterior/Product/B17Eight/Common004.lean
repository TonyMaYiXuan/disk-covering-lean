module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Common004.Data
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Common004.Data
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Eight.Common004

private def parts : List (List (Nat × Nat)) :=
  [part062Rows, part063Rows, part064Rows, part065Rows,
    part066Rows, part067Rows, part068Rows, part069Rows,
    part070Rows, part071Rows, part072Rows, part073Rows,
    part074Rows, part075Rows, part076Rows, part077Rows]

private theorem checked : CommonCheck.check parts = true := by native_decide

theorem part062Gate :
    part062Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨0, by decide⟩
def part062 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part062Rows part062Gate

theorem part063Gate :
    part063Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨1, by decide⟩
def part063 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part063Rows part063Gate

theorem part064Gate :
    part064Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨2, by decide⟩
def part064 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part064Rows part064Gate

theorem part065Gate :
    part065Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨3, by decide⟩
def part065 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part065Rows part065Gate

theorem part066Gate :
    part066Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨4, by decide⟩
def part066 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part066Rows part066Gate

theorem part067Gate :
    part067Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨5, by decide⟩
def part067 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part067Rows part067Gate

theorem part068Gate :
    part068Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨6, by decide⟩
def part068 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part068Rows part068Gate

theorem part069Gate :
    part069Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨7, by decide⟩
def part069 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part069Rows part069Gate

theorem part070Gate :
    part070Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨8, by decide⟩
def part070 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part070Rows part070Gate

theorem part071Gate :
    part071Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨9, by decide⟩
def part071 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part071Rows part071Gate

theorem part072Gate :
    part072Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨10, by decide⟩
def part072 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part072Rows part072Gate

theorem part073Gate :
    part073Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨11, by decide⟩
def part073 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part073Rows part073Gate

theorem part074Gate :
    part074Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨12, by decide⟩
def part074 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part074Rows part074Gate

theorem part075Gate :
    part075Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨13, by decide⟩
def part075 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part075Rows part075Gate

theorem part076Gate :
    part076Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨14, by decide⟩
def part076 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part076Rows part076Gate

theorem part077Gate :
    part077Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨15, by decide⟩
def part077 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part077Rows part077Gate

def certified : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight := join [part062, part063, part064, part065, part066, part067, part068, part069, part070, part071, part072, part073, part074, part075, part076, part077]

end DiskCovering.N27.Posterior.Product.B17Eight.Common004
