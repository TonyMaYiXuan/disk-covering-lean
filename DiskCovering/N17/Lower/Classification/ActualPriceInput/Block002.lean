module

public import DiskCovering.N17.Lower.Classification.ActualPriceInput.Data
meta import DiskCovering.N17.Lower.Classification.ActualPriceInput.Data

@[expose] public section

namespace DiskCovering.N17.Classification.ActualPrice.Block002

def rows : List PriceEvidence := [evidence16, evidence17, evidence18, evidence19, evidence20, evidence21, evidence22, evidence23]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : rows.all PriceEvidence.check = true := by
  native_decide

end DiskCovering.N17.Classification.ActualPrice.Block002
