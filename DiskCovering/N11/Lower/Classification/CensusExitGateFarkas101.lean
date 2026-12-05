module

public import DiskCovering.N11.Lower.Classification.CensusCertificate
meta import DiskCovering.N11.Lower.Classification.CensusCertificate

@[expose] public section

namespace DiskCovering.N11.ProofTasks

open DiskCovering.N11.Classification

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem farkas101Check11_true :
    checkFarkasTable actualCensus11.farkas101 10 271 = true := by
  native_decide

end DiskCovering.N11.ProofTasks
