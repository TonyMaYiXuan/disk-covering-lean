module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Common002.Data
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Common002.Data
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Eight.Common002

private def parts : List (List (Nat × Nat)) :=
  [part031Rows, part032Rows, part033Rows, part034Rows,
    part035Rows, part036Rows, part037Rows, part038Rows,
    part039Rows, part040Rows, part041Rows, part042Rows,
    part043Rows, part044Rows, part045Rows, part046Rows]

private theorem checked : CommonCheck.check parts = true := by native_decide

theorem part031Gate :
    part031Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨0, by decide⟩
def part031 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part031Rows part031Gate

theorem part032Gate :
    part032Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨1, by decide⟩
def part032 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part032Rows part032Gate

theorem part033Gate :
    part033Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨2, by decide⟩
def part033 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part033Rows part033Gate

theorem part034Gate :
    part034Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨3, by decide⟩
def part034 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part034Rows part034Gate

theorem part035Gate :
    part035Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨4, by decide⟩
def part035 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part035Rows part035Gate

theorem part036Gate :
    part036Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨5, by decide⟩
def part036 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part036Rows part036Gate

theorem part037Gate :
    part037Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨6, by decide⟩
def part037 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part037Rows part037Gate

theorem part038Gate :
    part038Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨7, by decide⟩
def part038 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part038Rows part038Gate

theorem part039Gate :
    part039Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨8, by decide⟩
def part039 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part039Rows part039Gate

theorem part040Gate :
    part040Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨9, by decide⟩
def part040 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part040Rows part040Gate

theorem part041Gate :
    part041Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨10, by decide⟩
def part041 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part041Rows part041Gate

theorem part042Gate :
    part042Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨11, by decide⟩
def part042 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part042Rows part042Gate

theorem part043Gate :
    part043Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨12, by decide⟩
def part043 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part043Rows part043Gate

theorem part044Gate :
    part044Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨13, by decide⟩
def part044 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part044Rows part044Gate

theorem part045Gate :
    part045Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨14, by decide⟩
def part045 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part045Rows part045Gate

theorem part046Gate :
    part046Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨15, by decide⟩
def part046 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part046Rows part046Gate

def certified : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight := join [part031, part032, part033, part034, part035, part036, part037, part038, part039, part040, part041, part042, part043, part044, part045, part046]

end DiskCovering.N27.Posterior.Product.B17Eight.Common002
