module

public import DiskCovering.N30.Lower.B18.Caps.StratumBank.Block000
public import DiskCovering.N30.Lower.B18.Caps.StratumBank.Block001
public import DiskCovering.N30.Lower.B18.Caps.StratumBank.Block002
public import DiskCovering.N30.Lower.B18.Caps.StratumBank.Block003
meta import DiskCovering.N30.Lower.B18.Caps.CutWords
meta import DiskCovering.N30.Lower.B18.Caps.StratumBank.Block000
meta import DiskCovering.N30.Lower.B18.Caps.StratumBank.Block001
meta import DiskCovering.N30.Lower.B18.Caps.StratumBank.Block002
meta import DiskCovering.N30.Lower.B18.Caps.StratumBank.Block003

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Caps.B18Actual.CapStrata
open StratumBank.B18Actual.CapStrata (block0 block1 block2 block3)

open DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords

def bank := Exact.Certificate.IndexedBlocks.ofCheckedLists check [block0, block1, block2, block3]

theorem strata_count : bank.val.size=57:=by native_decide

end DiskCovering.N30.Lower.B18.Caps.B18Actual.CapStrata
