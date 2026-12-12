module

public import DiskCovering.N11.Lower.Classification.Frontier.FiniteChecks
meta import DiskCovering.N11.Lower.Classification.Frontier.FiniteChecks

@[expose] public section

namespace DiskCovering.N11.Lower.Classification.ProofTasks
open Frontier.Frontier11
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem enumeration101Check11_true : enumeration101Check = true := by
  native_decide
end DiskCovering.N11.Lower.Classification.ProofTasks
