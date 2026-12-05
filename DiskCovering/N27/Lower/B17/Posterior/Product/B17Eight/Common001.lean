module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Common001.Data
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.Common001.Data
public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck
meta import DiskCovering.N27.Lower.B17.Posterior.Product.B17Eight.CommonCheck

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Eight.Common001

private def parts : List (List (Nat × Nat)) :=
  [part015Rows, part016Rows, part017Rows, part018Rows,
    part019Rows, part020Rows, part021Rows, part022Rows,
    part023Rows, part024Rows, part025Rows, part026Rows,
    part027Rows, part028Rows, part029Rows, part030Rows]

private theorem checked : CommonCheck.check parts = true := by native_decide

theorem part015Gate :
    part015Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨0, by decide⟩
def part015 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part015Rows part015Gate

theorem part016Gate :
    part016Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨1, by decide⟩
def part016 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part016Rows part016Gate

theorem part017Gate :
    part017Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨2, by decide⟩
def part017 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part017Rows part017Gate

theorem part018Gate :
    part018Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨3, by decide⟩
def part018 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part018Rows part018Gate

theorem part019Gate :
    part019Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨4, by decide⟩
def part019 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part019Rows part019Gate

theorem part020Gate :
    part020Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨5, by decide⟩
def part020 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part020Rows part020Gate

theorem part021Gate :
    part021Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨6, by decide⟩
def part021 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part021Rows part021Gate

theorem part022Gate :
    part022Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨7, by decide⟩
def part022 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part022Rows part022Gate

theorem part023Gate :
    part023Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨8, by decide⟩
def part023 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part023Rows part023Gate

theorem part024Gate :
    part024Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨9, by decide⟩
def part024 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part024Rows part024Gate

theorem part025Gate :
    part025Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨10, by decide⟩
def part025 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part025Rows part025Gate

theorem part026Gate :
    part026Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨11, by decide⟩
def part026 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part026Rows part026Gate

theorem part027Gate :
    part027Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨12, by decide⟩
def part027 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part027Rows part027Gate

theorem part028Gate :
    part028Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨13, by decide⟩
def part028 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part028Rows part028Gate

theorem part029Gate :
    part029Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨14, by decide⟩
def part029 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part029Rows part029Gate

theorem part030Gate :
    part030Rows.all (directCheck b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight (coreMask DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight)) = true :=
  CommonCheck.partGate checked ⟨15, by decide⟩
def part030 : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight :=
  direct 16 b17Exit DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight DiskCovering.N27.PhaseClosure.B17ProductFinite.coreEight DiskCovering.N27.PhaseClosure.B17ProductFinite.context_eight_core part030Rows part030Gate

def certified : Block 16 DiskCovering.N27.PhaseClosure.B17ProductFinite.contextEight := join [part015, part016, part017, part018, part019, part020, part021, part022, part023, part024, part025, part026, part027, part028, part029, part030]

end DiskCovering.N27.Posterior.Product.B17Eight.Common001
