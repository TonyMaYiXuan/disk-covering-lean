module

public import DiskCovering.N17.Lower.Classification.ActualPriceInput.Data
meta import DiskCovering.N17.Lower.Classification.ActualPriceInput.Data

@[expose] public section

namespace DiskCovering.N17.Classification.ActualPrice.Block004

def rows : List PriceEvidence := [evidence32, evidence33, evidence34, evidence35, evidence36, evidence37, evidence38, evidence39]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : rows.all PriceEvidence.check = true := by
  native_decide

end DiskCovering.N17.Classification.ActualPrice.Block004
