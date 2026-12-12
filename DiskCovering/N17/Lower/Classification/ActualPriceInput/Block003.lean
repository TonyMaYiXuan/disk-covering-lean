module

public import DiskCovering.N17.Lower.Classification.ActualPriceInput.Data
meta import DiskCovering.N17.Lower.Classification.ActualPriceInput.Data

@[expose] public section

namespace DiskCovering.N17.Lower.Classification.ActualPriceInput.ActualPrice.Block003
open DiskCovering.N17.Lower.Classification.ActualPrice (PriceEvidence)

def rows : List PriceEvidence := [evidence24, evidence25, evidence26, evidence27, evidence28, evidence29, evidence30, evidence31]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : rows.all DiskCovering.N17.Lower.Classification.ActualPrice.PriceEvidence.check = true := by
  native_decide

end DiskCovering.N17.Lower.Classification.ActualPriceInput.ActualPrice.Block003
