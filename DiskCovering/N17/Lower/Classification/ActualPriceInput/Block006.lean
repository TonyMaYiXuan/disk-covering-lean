module

public import DiskCovering.N17.Lower.Classification.ActualPriceInput.Data
meta import DiskCovering.N17.Lower.Classification.ActualPriceInput.Data

@[expose] public section

namespace DiskCovering.N17.Classification.ActualPrice.Block006

def rows : List PriceEvidence := [evidence48, evidence49, evidence50, evidence51, evidence52, evidence53, evidence54, evidence55]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : rows.all PriceEvidence.check = true := by
  native_decide

end DiskCovering.N17.Classification.ActualPrice.Block006
