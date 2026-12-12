module

public import DiskCovering.N29.Lower.B16.K11.PriceCheck
meta import DiskCovering.N29.Lower.B16.K11.PriceCheck

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.AnchorBlocks.Classification.SixteenRingCore.Eleven.Annular.Anchor
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct (anchorBlock)

set_option maxRecDepth 1000000 in
theorem anchorBlock000 : anchorBlock 0 1696 = true := by native_decide

set_option maxRecDepth 1000000 in
theorem anchorBlock001 : anchorBlock 1696 1561 = true := by native_decide

set_option maxRecDepth 1000000 in
theorem anchorBlock002 : anchorBlock 3257 1581 = true := by native_decide

set_option maxRecDepth 1000000 in
theorem anchorBlock003 : anchorBlock 4838 1904 = true := by native_decide

end DiskCovering.N29.Lower.B16.K11.AnchorBlocks.Classification.SixteenRingCore.Eleven.Annular.Anchor
