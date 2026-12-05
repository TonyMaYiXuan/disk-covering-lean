module

public import DiskCovering.N11.Lower.Classification.CensusExitSparseRuntime
meta import DiskCovering.N11.Lower.Classification.CensusExitSparseRuntime
public import DiskCovering.N11.Lower.Classification.CensusExitEnumerationSplit
meta import DiskCovering.N11.Lower.Classification.CensusExitEnumerationSplit

@[expose] public section

namespace DiskCovering.N11.ProofTasks

open DiskCovering.N11.Frontier11

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem enumeration92Branch07_11 : enumeration92BranchCheck 7 = true := by
  native_decide

end DiskCovering.N11.ProofTasks
