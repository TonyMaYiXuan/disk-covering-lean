module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Common003.Data
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Common003.Data
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Eight.Common003

private def parts : List (List (Nat × Nat)) :=
  [part047Rows, part048Rows, part049Rows, part050Rows,
    part051Rows, part052Rows, part053Rows, part054Rows,
    part055Rows, part056Rows, part057Rows, part058Rows,
    part059Rows, part060Rows, part061Rows]

private theorem checked : CommonCheck.check parts = true := by native_decide

theorem part047Gate :
    part047Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨0, by decide⟩
def part047 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part047Rows part047Gate

theorem part048Gate :
    part048Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨1, by decide⟩
def part048 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part048Rows part048Gate

theorem part049Gate :
    part049Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨2, by decide⟩
def part049 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part049Rows part049Gate

theorem part050Gate :
    part050Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨3, by decide⟩
def part050 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part050Rows part050Gate

theorem part051Gate :
    part051Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨4, by decide⟩
def part051 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part051Rows part051Gate

theorem part052Gate :
    part052Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨5, by decide⟩
def part052 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part052Rows part052Gate

theorem part053Gate :
    part053Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨6, by decide⟩
def part053 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part053Rows part053Gate

theorem part054Gate :
    part054Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨7, by decide⟩
def part054 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part054Rows part054Gate

theorem part055Gate :
    part055Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨8, by decide⟩
def part055 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part055Rows part055Gate

theorem part056Gate :
    part056Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨9, by decide⟩
def part056 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part056Rows part056Gate

theorem part057Gate :
    part057Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨10, by decide⟩
def part057 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part057Rows part057Gate

theorem part058Gate :
    part058Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨11, by decide⟩
def part058 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part058Rows part058Gate

theorem part059Gate :
    part059Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨12, by decide⟩
def part059 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part059Rows part059Gate

theorem part060Gate :
    part060Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨13, by decide⟩
def part060 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part060Rows part060Gate

theorem part061Gate :
    part061Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨14, by decide⟩
def part061 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part061Rows part061Gate

def certified : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight := join [part047, part048, part049, part050, part051, part052, part053, part054, part055, part056, part057, part058, part059, part060, part061]

end DiskCovering.N27.Posterior.Product.B17Eight.Common003
