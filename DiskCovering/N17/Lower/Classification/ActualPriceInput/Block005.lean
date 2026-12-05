module

public import DiskCovering.N17.Lower.Classification.ActualPriceInput.Data
meta import DiskCovering.N17.Lower.Classification.ActualPriceInput.Data

@[expose] public section

namespace DiskCovering.N17.Classification.ActualPrice.Block005

def rows : List PriceEvidence := [evidence40, evidence41, evidence42, evidence43, evidence44, evidence45, evidence46, evidence47]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : rows.all PriceEvidence.check = true := by
  native_decide

end DiskCovering.N17.Classification.ActualPrice.Block005
